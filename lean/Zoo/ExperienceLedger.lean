/-
  Authors: Antje Worring, Zoo Labs Foundation Research

  Experience Ledger: HLLM / GRPO Semantic Memory Integrity & Privacy Boundary

  Formal verification of:
  1. Append-only hash-chain prefix preservation & tamper-evidence:
     appending preserves all historical prefixes, indices, and under an
     injective compression function equal tip hashes force identical payload
     histories.
  2. Private-tier non-export firewall: ephemeral records are NEVER exportable;
     personal and workspace records CANNOT cross the outbound federation
     boundary without an explicit matching signed capability witness.
  3. Non-negative reputation accounting and exact zero-sum GRPO group-relative
     advantage centering (`∑_i (k · r_i - ∑_j r_j) = 0`).

  Maps to:
  - ZIP-001: DSO & Experience Ledger
  - hllm-training-free-grpo.tex
  - experience-ledger.tex
-/

import Mathlib.Data.Nat.Defs
import Mathlib.Data.Int.Defs
import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace Zoo.ExperienceLedger

/-! ## 1. Privacy Tiers & Outbound Federation Firewall -/

/-- Privacy classification of a semantic experience record. -/
inductive PrivacyTier where
  | ephemeral      -- Never persisted or exported (session-local)
  | personal       -- Private user memory; requires explicit signed capability
  | workspace      -- Org-scoped memory; requires explicit signed capability
  | publicCommons  -- Open commons; freely federatable
  deriving DecidableEq, Repr

/-- Explicit capability witness authorizing export of a specific record. -/
structure ExportCapability where
  recordId : Nat
  issuer : Nat
  validSig : Bool
  deriving DecidableEq, Repr

/-- A semantic experience entry in the ledger. -/
structure MemoryRecord where
  id : Nat
  payloadHash : Nat
  tier : PrivacyTier
  contributor : Nat
  epoch : Nat
  deriving DecidableEq, Repr

/-- Outbound federation firewall predicate.
    - `ephemeral`: ALWAYS blocked (even with a capability).
    - `personal` / `workspace`: blocked unless accompanied by a valid
      signature-verified capability matching `r.id`.
    - `publicCommons`: allowed. -/
def canExport (r : MemoryRecord) (cap : Option ExportCapability) : Bool :=
  match r.tier with
  | .ephemeral => false
  | .personal =>
      match cap with
      | some c => decide (c.recordId = r.id) && c.validSig
      | none => false
  | .workspace =>
      match cap with
      | some c => decide (c.recordId = r.id) && c.validSig
      | none => false
  | .publicCommons => true

/-- Ephemeral records NEVER satisfy the outbound federation predicate, even
    if a caller presents an arbitrary capability witness. -/
theorem ephemeral_never_exported (r : MemoryRecord) (cap : Option ExportCapability)
    (h_eph : r.tier = .ephemeral) :
    canExport r cap = false := by
  simp [canExport, h_eph]

/-- Personal records cannot be exported without a capability witness. -/
theorem personal_blocked_without_capability (r : MemoryRecord)
    (h_pers : r.tier = .personal) :
    canExport r none = false := by
  simp [canExport, h_pers]

/-- Workspace records cannot be exported without a capability witness. -/
theorem workspace_blocked_without_capability (r : MemoryRecord)
    (h_ws : r.tier = .workspace) :
    canExport r none = false := by
  simp [canExport, h_ws]

/-- Capability soundness: if a personal record passes the outbound firewall,
    there MUST exist a signature-verified capability bound to its exact `id`. -/
theorem personal_export_requires_valid_capability (r : MemoryRecord)
    (cap : Option ExportCapability)
    (h_pers : r.tier = .personal)
    (h_exp : canExport r cap = true) :
    ∃ c : ExportCapability, cap = some c ∧ c.recordId = r.id ∧ c.validSig = true := by
  cases cap with
  | none => simp [canExport, h_pers] at h_exp
  | some c =>
      simp only [canExport, h_pers, Bool.and_eq_true, decide_eq_true_eq] at h_exp
      exact ⟨c, rfl, h_exp.1, h_exp.2⟩

/-- A mismatched capability token (wrong `recordId`) cannot export a personal record. -/
theorem mismatched_capability_rejected (r : MemoryRecord) (c : ExportCapability)
    (h_pers : r.tier = .personal)
    (h_ne : c.recordId ≠ r.id) :
    canExport r (some c) = false := by
  simp [canExport, h_pers, h_ne]

/-- Batch federation firewall: filtering a mixed store with `canExport` emits
    zero ephemeral records and zero un-authorized personal records. -/
def filterOutbound (batch : List (MemoryRecord × Option ExportCapability)) :
    List (MemoryRecord × Option ExportCapability) :=
  batch.filter (fun p => canExport p.1 p.2)

theorem outbound_batch_no_ephemeral
    (batch : List (MemoryRecord × Option ExportCapability))
    (p : MemoryRecord × Option ExportCapability)
    (hp : p ∈ filterOutbound batch) :
    p.1.tier ≠ .ephemeral := by
  simp only [filterOutbound, List.mem_filter] at hp
  intro heph
  have hfalse := ephemeral_never_exported p.1 p.2 heph
  rw [hfalse] at hp
  exact Bool.false_ne_true hp.2

/-! ## 2. Append-Only Hash-Chain Prefix Preservation -/

/-- Collision-resistant hash combiner (parametric, zero global assumptions). -/
structure HashCombiner where
  combine : Nat → Nat → Nat
  injective : ∀ a₁ b₁ a₂ b₂, combine a₁ b₁ = combine a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂

/-- Append a new record to the tip of the ledger chain. -/
def appendRecord (chain : List MemoryRecord) (r : MemoryRecord) : List MemoryRecord :=
  chain ++ [r]

/-- Prefix preservation: appending a record preserves the entire prior chain
    as a strict prefix. -/
theorem append_preserves_prefix (chain : List MemoryRecord) (r : MemoryRecord) :
    chain <+: appendRecord chain r :=
  ⟨[r], rfl⟩

/-- Index preservation: every historical record remains at its exact index after append. -/
theorem append_preserves_history_index (chain : List MemoryRecord) (r : MemoryRecord)
    (i : Nat) (hi : i < chain.length) :
    (appendRecord chain r)[i]'(by simp [appendRecord]; omega) = chain[i]'hi := by
  exact List.getElem_append_left hi

/-- Recursive hash chain computed from newest-first (head = tip, tail = history). -/
def chainDigest (H : HashCombiner) : List MemoryRecord → Nat
  | [] => 0
  | r :: rest => H.combine (chainDigest H rest) r.payloadHash

/-- Collision-free history binding: two equal-length chains with identical tip
    digest under `H` have identical payload hash histories at every position. -/
theorem hash_chain_history_binding (H : HashCombiner) :
    ∀ (c₁ c₂ : List MemoryRecord),
      c₁.length = c₂.length →
      chainDigest H c₁ = chainDigest H c₂ →
      c₁.map (·.payloadHash) = c₂.map (·.payloadHash)
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | r₁ :: rest₁, r₂ :: rest₂, hlen, hdig => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [chainDigest] at hdig
      obtain ⟨hrest_dig, hpay⟩ := H.injective _ _ _ _ hdig
      have ih := hash_chain_history_binding H rest₁ rest₂ hlen hrest_dig
      simp [List.map_cons, hpay, ih]

/-! ## 3. Non-Negative Reputation Accounting & GRPO Advantage Centering -/

/-- Reputation update clamped at zero so balances never underflow into negative debt. -/
def updateReputation (rep : Nat) (delta : Int) : Nat :=
  Int.toNat (max 0 ((rep : Int) + delta))

/-- Reputation accounting is always non-negative when embedded in `Int`. -/
theorem reputation_always_nonneg (rep : Nat) (delta : Int) :
    (0 : Int) ≤ (updateReputation rep delta : Int) := by
  exact Int.natCast_nonneg _

/-- Any strictly positive reward strictly increases contributor reputation. -/
theorem positive_reward_increases_reputation (rep : Nat) (delta : Int)
    (hpos : 0 < delta) :
    updateReputation rep delta > rep := by
  unfold updateReputation
  omega

/-- Severe slashing penalties cannot cause reputation underflow; balance clamps to `0`. -/
theorem slash_clamps_to_zero (rep : Nat) (penalty : Int)
    (h_big : (rep : Int) + penalty ≤ 0) :
    updateReputation rep penalty = 0 := by
  unfold updateReputation
  have hmax : max 0 ((rep : Int) + penalty) = 0 := max_eq_left h_big
  rw [hmax]
  rfl

/-- Helper: sum of `(k * r - c)` over a list `rs`. -/
theorem sum_scaled_centered (k c : Int) :
    ∀ (rs : List Int),
      (rs.map (fun r => k * r - c)).sum = k * rs.sum - (rs.length : Int) * c
  | [] => by simp
  | r :: rest => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ih := sum_scaled_centered k c rest
      linarith

/-- GRPO group-relative advantage conservation: for any group of `k` rewards `rs`,
    the scaled centered advantages `A_i = k · r_i - ∑_j r_j` sum to **exact zero**
    (zero-mean policy gradient normalization without floating-point drift). -/
theorem grpo_centered_advantage_zero_sum (rs : List Int) :
    (rs.map (fun r => (rs.length : Int) * r - rs.sum)).sum = 0 := by
  rw [sum_scaled_centered]
  ring

end Zoo.ExperienceLedger
