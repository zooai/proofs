/-
  Authors: Antje Worring, Zoo Labs Foundation Research

  Per-LLM Training Chain: Deterministic Gradient Ordering & Attribution-Graph Acyclicity

  Formal verification of:
  1. Canonical gradient reduction determinism: sorting updates by unique
     canonical transaction index produces a unique sequence across all honest
     nodes, guaranteeing identical accumulator states regardless of P2P arrival
     order (even for non-commutative state transitions!).
  2. DAG acyclicity of contribution attribution graphs: causal block-height
     ordering forbids cycles and self-attribution, and appending new causal
     contributions preserves acyclicity.
  3. Conservation of attribution weights: fixed-point basis-point attribution
     shares sum to exactly `10000` (100%) and revenue payouts never exceed the
     available pool.

  Maps to:
  - ZIP-0400: AI Assistant Inference & Training
  - ZIP-0401: Per-LLM Training Chains
  - ZIP-0405: Reproducible Training
  - ZIP-0418: Contributor Compensation
  - zoo-per-llm-chain-soundness.tex
-/

import Mathlib.Data.Nat.Defs
import Mathlib.Data.Int.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

namespace Zoo.PerLlmChainOrdering

/-! ## 1. Deterministic Canonical Gradient Ordering -/

/-- A signed gradient update committed to a per-LLM training chain block. -/
structure GradUpdate where
  txIndex : Nat
  nodeId : Nat
  delta : Int
  deriving DecidableEq, Repr

/-- Canonical comparator ordering gradient updates by `txIndex`. -/
def byTxIndex (a b : GradUpdate) : Bool :=
  a.txIndex ≤ b.txIndex

/-- Canonical deterministic sorting of a batch of gradient updates. -/
def canonicalOrder (us : List GradUpdate) : List GradUpdate :=
  us.mergeSort byTxIndex

/-- Sequential gradient accumulator reduction. -/
def reduceGradients (init : Int) (us : List GradUpdate) : Int :=
  us.foldl (fun acc u => acc + u.delta) init

/-- Accumulator reduction equals `init + ∑ delta`. -/
theorem reduce_eq_init_add_sum (us : List GradUpdate) :
    ∀ init : Int, reduceGradients init us = init + (us.map (·.delta)).sum := by
  induction us with
  | nil => intro init; simp [reduceGradients]
  | cons u rest ih =>
      intro init
      simp only [reduceGradients, List.foldl_cons, List.map_cons, List.sum_cons]
      have h := ih (init + u.delta)
      simp only [reduceGradients] at h
      omega

/-- Exact integer gradient reduction is invariant across any permutation of
    a batch of updates received in arbitrary P2P arrival order. -/
theorem gradient_reduction_perm_invariant (init : Int) (u₁ u₂ : List GradUpdate)
    (hperm : u₁.Perm u₂) :
    reduceGradients init u₁ = reduceGradients init u₂ := by
  rw [reduce_eq_init_add_sum, reduce_eq_init_add_sum]
  have hmap : (u₁.map (·.delta)).Perm (u₂.map (·.delta)) := hperm.map _
  rw [hmap.sum_eq]

/-- Helper: if two lists are permutations of each other and both are strictly
    increasing in `txIndex` (meaning unique `txIndex` per update), they are
    element-for-element identical. -/
theorem strict_sorted_perm_eq : ∀ (l₁ l₂ : List GradUpdate),
    l₁.Perm l₂ →
    l₁.Pairwise (fun a b => a.txIndex < b.txIndex) →
    l₂.Pairwise (fun a b => a.txIndex < b.txIndex) →
    l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => by simpa using hp.length_eq
  | _ :: _, [], hp, _, _ => by simpa using hp.length_eq
  | a :: as, b :: bs, hp, h₁, h₂ => by
      rw [List.pairwise_cons] at h₁ h₂
      obtain ⟨ha_lt, has_sort⟩ := h₁
      obtain ⟨hb_lt, hbs_sort⟩ := h₂
      have ha_in : a ∈ b :: bs := hp.subset (by simp)
      have hb_in : b ∈ a :: as := hp.symm.subset (by simp)
      have hab : a = b := by
        rcases List.mem_cons.mp ha_in with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_as
          · rfl
          · have hlt1 : b.txIndex < a.txIndex := hb_lt a ha_bs
            have hlt2 : a.txIndex < b.txIndex := ha_lt b hb_as
            omega
      subst hab
      have htail_perm : as.Perm bs := hp.cons_inv
      rw [strict_sorted_perm_eq as bs htail_perm has_sort hbs_sort]

/-- Deterministic state transition theorem: even for an arbitrary
    NON-COMMUTATIVE training step `step : S → GradUpdate → S` (such as
    momentum/Adam updates or quantization rounding), any two honest nodes
    that canonically sort permutations of the same unique-index batch reach
    the exact same final state. -/
theorem canonical_noncommutative_determinism {S : Type}
    (step : S → GradUpdate → S) (init : S)
    (l₁ l₂ : List GradUpdate)
    (hperm : l₁.Perm l₂)
    (h₁ : l₁.Pairwise (fun a b => a.txIndex < b.txIndex))
    (h₂ : l₂.Pairwise (fun a b => a.txIndex < b.txIndex)) :
    l₁.foldl step init = l₂.foldl step init := by
  rw [strict_sorted_perm_eq l₁ l₂ hperm h₁ h₂]

/-! ## 2. Attribution-Graph DAG Acyclicity -/

/-- A causal contribution attribution graph where every directed attribution
    edge `u → v` ("contribution `u` builds on `v`") strictly decreases the
    block/epoch rank (`rank v < rank u`). -/
structure AttributionGraph where
  rank : Nat → Nat
  edge : Nat → Nat → Prop
  h_causal : ∀ u v, edge u v → rank v < rank u

/-- Transitive reachability (paths of length `≥ 1`) in an attribution graph. -/
inductive Reachable (g : AttributionGraph) : Nat → Nat → Prop where
  | single {u v : Nat} : g.edge u v → Reachable g u v
  | step {u v w : Nat} : g.edge u v → Reachable g v w → Reachable g u w

/-- Every non-empty attribution path strictly decreases causal rank. -/
theorem reachable_rank_lt (g : AttributionGraph) {u v : Nat}
    (h : Reachable g u v) :
    g.rank v < g.rank u := by
  induction h with
  | single he => exact g.h_causal _ _ he
  | step he _ ih => exact lt_trans ih (g.h_causal _ _ he)

/-- DAG Acyclicity: no contribution node can transitively attribute to itself. -/
theorem attribution_dag_acyclic (g : AttributionGraph) (u : Nat) :
    ¬ Reachable g u u := by
  intro hcycle
  have hlt := reachable_rank_lt g hcycle
  omega

/-- Antisymmetry of reachability: no mutual attribution cycles (`u →* v →* u`). -/
theorem attribution_no_mutual_cycle (g : AttributionGraph) (u v : Nat)
    (huv : Reachable g u v) :
    ¬ Reachable g v u := by
  intro hvu
  have h1 := reachable_rank_lt g huv
  have h2 := reachable_rank_lt g hvu
  omega

/-- Appending a new contribution `newId` at a strictly higher rank than all
    cited parents preserves the causal DAG invariant. -/
def appendContribution (g : AttributionGraph) (newId newRank : Nat)
    (parents : List Nat)
    (h_fresh : ∀ u v, g.edge u v → u ≠ newId ∧ v ≠ newId)
    (h_no_self : newId ∉ parents)
    (h_parents : ∀ p ∈ parents, g.rank p < newRank) : AttributionGraph where
  rank := fun x => if x = newId then newRank else g.rank x
  edge := fun u v => g.edge u v ∨ (u = newId ∧ v ∈ parents)
  h_causal := by
    intro u v he
    rcases he with h_old | ⟨hu_eq, hv_mem⟩
    · have ⟨hu_ne, hv_ne⟩ := h_fresh u v h_old
      simp only [if_neg hu_ne, if_neg hv_ne]
      exact g.h_causal u v h_old
    · have hv_ne : v ≠ newId := fun h => h_no_self (h ▸ hv_mem)
      rw [hu_eq]
      simp only [ite_true, if_neg hv_ne]
      exact h_parents v hv_mem

/-- The extended attribution graph after appending a causal contribution
    remains strictly acyclic. -/
theorem append_contribution_acyclic (g : AttributionGraph) (newId newRank : Nat)
    (parents : List Nat)
    (h_fresh : ∀ u v, g.edge u v → u ≠ newId ∧ v ≠ newId)
    (h_no_self : newId ∉ parents)
    (h_parents : ∀ p ∈ parents, g.rank p < newRank)
    (u : Nat) :
    ¬ Reachable (appendContribution g newId newRank parents h_fresh h_no_self h_parents) u u :=
  attribution_dag_acyclic _ u

/-! ## 3. Conservation of Attribution Weights (`∑ w_i = 10000` BPS) -/

/-- Fixed-point basis points denominator (`10000` = 100.00% = `1`). -/
def BPS : Nat := 10000

/-- Floor-allocated basis-point share for contributor weight `w` out of `W`. -/
def bpsShare (W w : Nat) : Nat :=
  if W = 0 then 0 else BPS * w / W

/-- Sum of floor-allocated basis-point shares never exceeds `BPS = 10000`. -/
theorem bps_shares_sum_le (W : Nat) :
    ∀ (weights : List Nat),
      (weights.map (fun w => BPS * w / W)).sum * W ≤ BPS * weights.sum
  | [] => by simp
  | w :: ws => by
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
      have hhead : BPS * w / W * W ≤ BPS * w := Nat.div_mul_le_self (BPS * w) W
      have ih := bps_shares_sum_le W ws
      omega

theorem bps_shares_bounded (weights : List Nat) :
    (weights.map (bpsShare weights.sum)).sum ≤ BPS := by
  by_cases hW : weights.sum = 0
  · rw [hW]
    have hzero : (weights.map (bpsShare 0)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      simp only [List.mem_map, bpsShare, ite_true] at hx
      obtain ⟨_, _, rfl⟩ := hx
      rfl
    omega
  · have hpos : 0 < weights.sum := Nat.pos_of_ne_zero hW
    have hmap : weights.map (bpsShare weights.sum) =
        weights.map (fun w => BPS * w / weights.sum) := by
      apply List.map_congr_left
      intro w _
      simp [bpsShare, hW]
    rw [hmap]
    exact Nat.le_of_mul_le_mul_right (bps_shares_sum_le weights.sum weights) hpos

/-- Normalized attribution vector assigning rounding dust to the canonical
    protocol treasury sink so total weight is conserved to exactly `BPS` (= 1). -/
def normalizedAttribution (weights : List Nat) : List Nat :=
  let shares := weights.map (bpsShare weights.sum)
  let dust := BPS - shares.sum
  dust :: shares

/-- Exact conservation of attribution weights: `∑_i w_i = 1` (in BPS = 10000). -/
theorem attribution_weights_conserved (weights : List Nat) :
    (normalizedAttribution weights).sum = BPS := by
  simp only [normalizedAttribution, List.sum_cons]
  have hle := bps_shares_bounded weights
  omega

/-- Revenue payout conservation: distributing `revenue` according to any
    attribution vector with `shares.sum = BPS` never exceeds `revenue`. -/
theorem attribution_payout_conserved (revenue : Nat) (shares : List Nat)
    (hsum : shares.sum = BPS) :
    (shares.map (fun s => revenue * s / BPS)).sum ≤ revenue := by
  have hmul : ∀ (xs : List Nat),
      (xs.map (fun s => revenue * s / BPS)).sum * BPS ≤ revenue * xs.sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x rest ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
        have hhead : revenue * x / BPS * BPS ≤ revenue * x :=
          Nat.div_mul_le_self (revenue * x) BPS
        omega
  have h := hmul shares
  rw [hsum] at h
  exact Nat.le_of_mul_le_mul_right h (by decide : 0 < BPS)

end Zoo.PerLlmChainOrdering
