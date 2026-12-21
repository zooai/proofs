/-
  Authors: Antje Worring, Zoo Labs Foundation Research

  Proof of Inference (PoI): Deterministic Verification & Floating-Point Non-Associativity

  Formal verification of deterministic quantized inference verification,
  constructive non-associativity of rounded arithmetic (motivating fixed-order
  integer quantization profiles / RepOps), Freivalds-style linear verification,
  and activation-trace Merkle commitment soundness.

  Maps to:
  - ZIP-0400: AI Assistant & Proof of Inference Specification
  - HIP-0095: Proof of Inference Protocol
  - HIP-1472: Deterministic Quantized Inference & Emission
  - proof-of-inference-soundness.tex
-/

import Mathlib.Data.Nat.Defs
import Mathlib.Data.Int.Defs
import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace Zoo.ProofOfInference

/-! ## 1. Deterministic Integer-Profile Verification -/

/-- A deterministic integer-profile inference model mapping an input digest
    to an output digest via exact fixed-point/integer arithmetic. -/
structure DeterministicProfile where
  eval : Nat → Nat

/-- Verification predicate: accepts `(x, y)` iff `y` matches exact evaluation. -/
def DeterministicProfile.verify (p : DeterministicProfile) (x y : Nat) : Prop :=
  p.eval x = y

/-- Uniqueness of verified output: two accepted outputs for the same input
    under a deterministic profile must be byte-identical. -/
theorem deterministic_verification_unique (p : DeterministicProfile)
    (x y₁ y₂ : Nat)
    (h₁ : p.verify x y₁)
    (h₂ : p.verify x y₂) :
    y₁ = y₂ := by
  exact h₁.symm.trans h₂

/-- Completeness / liveness for honest provers: evaluating the deterministic
    profile always passes verification. -/
theorem honest_prover_accepted (p : DeterministicProfile) (x : Nat) :
    p.verify x (p.eval x) := rfl

/-- Soundness against fabrication: any output differing from the canonical
    evaluation is rejected. -/
theorem fabricated_output_rejected (p : DeterministicProfile) (x y : Nat)
    (h_diff : y ≠ p.eval x) :
    ¬ p.verify x y := by
  intro hv
  exact h_diff hv.symm

/-! ## 2. Constructive Witness of Floating-Point / Rounded Non-Associativity -/

/-- Fixed-precision rounded addition at quantum step `s` (models floating-point
    truncation/rounding after each pairwise addition in parallel GPU reductions). -/
def roundAdd (s : Int) (a b : Int) : Int :=
  ((a + b) / s) * s

/-- Constructive witness of non-associativity under rounded addition:
    `roundAdd 10 (roundAdd 10 4 4) 6 = 0` whereas
    `roundAdd 10 4 (roundAdd 10 4 6) = 10`.
    This proves why hardware-dependent parallel reduction orders diverge under
    floating-point rounding and cannot yield byte-identical consensus. -/
theorem rounded_add_not_associative :
    ∃ a b c : Int,
      roundAdd 10 (roundAdd 10 a b) c ≠ roundAdd 10 a (roundAdd 10 b c) := by
  refine ⟨4, 4, 6, ?_⟩
  decide

/-- Mantissa-absorption witness (models IEEE-754 absorption when summing a large
    accumulator with small increments in different reduction orders):
    `(10000 ⊕ 1) ⊕ 1 = 10000` while `10000 ⊕ (1 ⊕ 1) = 10002` at quantum `2`. -/
theorem mantissa_absorption_witness :
    roundAdd 2 (roundAdd 2 10000 1) 1 ≠ roundAdd 2 10000 (roundAdd 2 1 1) := by
  decide

/-- By contrast, exact integer quantized accumulation is strictly associative,
    so any parenthesization yields byte-identical consensus sums. -/
theorem exact_int_add_associative (a b c : Int) :
    (a + b) + c = a + (b + c) := by
  omega

/-- Exact integer reduction of a list of quantized partial products is invariant
    under list concatenation (tree reduction = sequential reduction). -/
theorem exact_reduction_tree_invariant (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  exact List.sum_append

/-! ## 3. Exact Integer Dot-Product & Freivalds Challenge Soundness -/

/-- Exact integer inner product between two quantized vectors. -/
def dotProd : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotProd as bs

/-- Honest prover passes every challenge vector `r`. -/
theorem challenge_honest_passes (r y expected : List Int)
    (h_eq : y = expected) :
    dotProd r y = dotProd r expected := by
  rw [h_eq]

/-- Linearity of exact integer inner product in the second argument. -/
theorem dotProd_add_right : ∀ (r u v : List Int),
    u.length = v.length →
    dotProd r (List.zipWith (· + ·) u v) = dotProd r u + dotProd r v
  | [], _, _, _ => by simp [dotProd]
  | _ :: _, [], [], _ => by simp [dotProd]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | x :: xs, a :: as, b :: bs, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zipWith_cons_cons, dotProd]
      have ih := dotProd_add_right xs as bs h
      linarith

/-- Standard basis vector `e_i` of length `n` with `1` at position `i` and `0` elsewhere. -/
def basisVec (n i : Nat) : List Int :=
  (List.range n).map (fun j => if j = i then 1 else 0)

/-- Dot product with a zero vector is zero. -/
theorem dotProd_zeros : ∀ (k : Nat) (v : List Int),
    dotProd (List.replicate k (0 : Int)) v = 0
  | 0, _ => by simp [dotProd]
  | _ + 1, [] => by simp [dotProd]
  | k + 1, _ :: vs => by
      simp only [List.replicate_succ, dotProd, zero_mul, zero_add]
      exact dotProd_zeros k vs

/-- If two equal-length output vectors differ at some coordinate, there exists
    a challenge vector detecting the discrepancy (completeness of linear challenge). -/
theorem discrepancy_has_detecting_challenge : ∀ (u v : List Int),
    u.length = v.length → u ≠ v →
    ∃ r : List Int, dotProd r u ≠ dotProd r v
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hne => by
      by_cases hab : a = b
      · subst hab
        have htail : as ≠ bs := fun h => hne (by rw [h])
        have hlen' : as.length = bs.length := by simpa using hlen
        obtain ⟨r, hr⟩ := discrepancy_has_detecting_challenge as bs hlen' htail
        refine ⟨0 :: r, ?_⟩
        simpa [dotProd] using hr
      · refine ⟨1 :: List.replicate as.length 0, ?_⟩
        simp only [dotProd, one_mul]
        rw [dotProd_zeros as.length as, dotProd_zeros as.length bs]
        omega

/-! ## 4. Activation-Trace Merkle Commitment Soundness -/

/-- A collision-resistant binary compression function (parametric over any
    injective compression oracle; no global unproved assumption). -/
structure CollisionResistantHash where
  compress : Nat → Nat → Nat
  injective : ∀ a₁ b₁ a₂ b₂, compress a₁ b₁ = compress a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂

/-- Binary Merkle tree over quantized layer activation digests. -/
inductive ActivationTree where
  | leaf (activationDigest : Nat)
  | node (left right : ActivationTree)
  deriving DecidableEq, Repr

/-- Compute the Merkle root commitment of an activation trace tree. -/
def ActivationTree.root (H : CollisionResistantHash) : ActivationTree → Nat
  | .leaf d => d
  | .node l r => H.compress (l.root H) (r.root H)

/-- Structural shape predicate ensuring two trees have the same topology
    (fixed by the model's layer graph). -/
def ActivationTree.sameShape : ActivationTree → ActivationTree → Prop
  | .leaf _, .leaf _ => True
  | .node l₁ r₁, .node l₂ r₂ => l₁.sameShape l₂ ∧ r₁.sameShape r₂
  | _, _ => False

/-- Merkle commitment binding: for any fixed model layer topology, equal root
    commitments force byte-identical activation traces across every layer. -/
theorem activation_merkle_binding (H : CollisionResistantHash) :
    ∀ (t₁ t₂ : ActivationTree),
      t₁.sameShape t₂ →
      t₁.root H = t₂.root H →
      t₁ = t₂
  | .leaf d₁, .leaf d₂, _, hroot => by
      simp only [ActivationTree.root] at hroot
      rw [hroot]
  | .leaf _, .node _ _, hshape, _ => False.elim hshape
  | .node _ _, .leaf _, hshape, _ => False.elim hshape
  | .node l₁ r₁, .node l₂ r₂, ⟨hL, hR⟩, hroot => by
      simp only [ActivationTree.root] at hroot
      obtain ⟨hrootL, hrootR⟩ := H.injective _ _ _ _ hroot
      have heqL := activation_merkle_binding H l₁ l₂ hL hrootL
      have heqR := activation_merkle_binding H r₁ r₂ hR hrootR
      rw [heqL, heqR]

/-- Contrapositive tamper-evidence: any alteration to any layer activation
    in a fixed-topology trace strictly changes the Merkle root commitment. -/
theorem activation_tamper_changes_root (H : CollisionResistantHash)
    (t₁ t₂ : ActivationTree)
    (hshape : t₁.sameShape t₂)
    (hdiff : t₁ ≠ t₂) :
    t₁.root H ≠ t₂.root H := by
  intro hroot
  exact hdiff (activation_merkle_binding H t₁ t₂ hshape hroot)

end Zoo.ProofOfInference
