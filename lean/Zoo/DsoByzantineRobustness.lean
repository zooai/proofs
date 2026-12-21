/-
  Authors: Antje Worring, Zoo Labs Foundation Research

  Decentralized Semantic Optimization (DSO): Byzantine Robustness & Secure Aggregation

  Formal proofs of:
  1. Coordinate-wise trimmed-mean & median breakdown bound under `f < n / 2`
     Byzantine clients: every retained coordinate and both the median and
     trimmed mean lie strictly inside the honest convex hull `[L, U]`
     regardless of arbitrary adversarial outliers (`±∞`).
  2. Multi-Krum quorum safety under `f < n / 3` Byzantine clients: every
     `(n - f)` quorum has a strict honest majority and any two quorums share
     at least one honest participant.
  3. Pairwise additive masking cancellation for secure federated aggregation:
     `∑_i (x_i + ∑_j m_{i,j}) = ∑_i x_i` whenever `m_{i,j} = -m_{j,i}`.

  Maps to:
  - ZIP-001: Decentralized Semantic Optimization (DSO)
  - zoo-dso.tex
-/

import Mathlib.Data.Nat.Defs
import Mathlib.Data.Int.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Tactic

namespace Zoo.DsoByzantineRobustness

open scoped BigOperators

/-! ## 1. Coordinate-Wise Trimmed-Mean & Median Breakdown Bound (`2f < n`) -/

/-- Helper: in a sorted (`Pairwise (· ≤ ·)`) list, every element at index
    `j ≤ i` is `≤ xs[i]`. -/
theorem sorted_getElem_le {xs : List Int} (hsort : xs.Pairwise (· ≤ ·))
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hji : j ≤ i) :
    xs[j] ≤ xs[i] := by
  rcases Nat.eq_or_lt_of_le hji with rfl | hlt
  · exact le_refl _
  · exact List.pairwise_iff_getElem.mp hsort j i hj hi hlt

/-- Helper: counting elements strictly less than `L` in a sorted list.
    If `xs[i] < L`, then all `i + 1` prefix elements `xs[0..i]` are `< L`,
    so `(xs.filter (· < L)).length ≥ i + 1`. -/
theorem sorted_filter_lt_ge_of_elem_lt : ∀ (xs : List Int) (L : Int) (i : Nat)
    (hi : i < xs.length),
    xs.Pairwise (· ≤ ·) →
    xs[i] < L →
    i + 1 ≤ (xs.filter (fun x => decide (x < L))).length
  | [], _, _, hi, _, _ => by simp at hi
  | x :: rest, L, 0, _, _, hlt => by
      simp only [List.getElem_cons_zero] at hlt
      simp [List.filter_cons, hlt]
  | x :: rest, L, k + 1, hi, hsort, hlt => by
      rw [List.pairwise_cons] at hsort
      obtain ⟨hx_le, hrest_sort⟩ := hsort
      simp only [List.getElem_cons_succ] at hlt
      have hk : k < rest.length := by simpa using hi
      have hx_lt : x < L := lt_of_le_of_lt (hx_le rest[k] (List.getElem_mem hk)) hlt
      have ih := sorted_filter_lt_ge_of_elem_lt rest L k hk hrest_sort hlt
      simp only [List.filter_cons, decide_eq_true hx_lt, ite_true, List.length_cons]
      omega

/-- Lower bound on trimmed coordinates: if at most `f` values are strictly below
    the honest minimum `L`, then every coordinate at index `i ≥ f` is `≥ L`. -/
theorem sorted_lower_bound_after_trim (xs : List Int) (L : Int) (f i : Nat)
    (hsort : xs.Pairwise (· ≤ ·))
    (hbyz_low : (xs.filter (fun x => decide (x < L))).length ≤ f)
    (hi_lo : f ≤ i)
    (hi_hi : i < xs.length) :
    L ≤ xs[i] := by
  by_contra hlt
  push_neg at hlt
  have hcnt := sorted_filter_lt_ge_of_elem_lt xs L i hi_hi hsort hlt
  omega

/-- Helper: counting elements strictly greater than `U` in a sorted list.
    If `xs[i] > U`, then all `xs.length - i` suffix elements `xs[i..n-1]` are `> U`,
    so `(xs.filter (· > U)).length ≥ xs.length - i`. -/
theorem sorted_filter_gt_ge_of_elem_gt : ∀ (xs : List Int) (U : Int) (i : Nat)
    (hi : i < xs.length),
    xs.Pairwise (· ≤ ·) →
    U < xs[i] →
    xs.length - i ≤ (xs.filter (fun x => decide (U < x))).length
  | [], _, _, hi, _, _ => by simp at hi
  | x :: rest, U, 0, _, hsort, hgt => by
      rw [List.pairwise_cons] at hsort
      obtain ⟨hx_le, _⟩ := hsort
      simp only [List.getElem_cons_zero] at hgt
      have hall : ∀ y ∈ rest, decide (U < y) = true := by
        intro y hy
        exact decide_eq_true (lt_of_lt_of_le hgt (hx_le y hy))
      have hrest_eq : rest.filter (fun y => decide (U < y)) = rest :=
        List.filter_eq_self.mpr hall
      simp [List.filter_cons, hgt, hrest_eq]
  | x :: rest, U, k + 1, hi, hsort, hgt => by
      rw [List.pairwise_cons] at hsort
      obtain ⟨_, hrest_sort⟩ := hsort
      simp only [List.getElem_cons_succ] at hgt
      have hk : k < rest.length := by simpa using hi
      have ih := sorted_filter_gt_ge_of_elem_gt rest U k hk hrest_sort hgt
      simp only [List.filter_cons, List.length_cons]
      split
      · simp only [List.length_cons]; omega
      · omega

/-- Upper bound on trimmed coordinates: if at most `f` values are strictly above
    the honest maximum `U`, then every coordinate at index `i` with `i + f < n`
    is `≤ U`. -/
theorem sorted_upper_bound_before_trim (xs : List Int) (U : Int) (f i : Nat)
    (hsort : xs.Pairwise (· ≤ ·))
    (hbyz_high : (xs.filter (fun x => decide (U < x))).length ≤ f)
    (hi_hi : i + f < xs.length) :
    xs[i]'(by omega) ≤ U := by
  by_contra hgt
  push_neg at hgt
  have hcnt := sorted_filter_gt_ge_of_elem_gt xs U i (by omega) hsort hgt
  omega

/-- Coordinate-wise `f`-trimmed slice of a sorted vector of `n` client updates:
    drops the `f` smallest and `f` largest values. -/
def trimmedSlice (xs : List Int) (f : Nat) : List Int :=
  (xs.drop f).take (xs.length - 2 * f)

/-- Length of the `f`-trimmed slice when `2 * f < n`. -/
theorem trimmedSlice_length (xs : List Int) (f : Nat) (h : 2 * f < xs.length) :
    (trimmedSlice xs f).length = xs.length - 2 * f := by
  simp only [trimmedSlice, List.length_take, List.length_drop]
  omega

/-- Trimmed-slice hull theorem: under `2 * f < n` with at most `f` outliers
    below `L` and at most `f` outliers above `U`, EVERY element of `trimmedSlice xs f`
    lies inside `[L, U]` regardless of arbitrary adversarial magnitudes (`±∞`). -/
theorem trimmed_slice_in_honest_hull (xs : List Int) (L U : Int) (f : Nat)
    (hsort : xs.Pairwise (· ≤ ·))
    (hbyz_low : (xs.filter (fun x => decide (x < L))).length ≤ f)
    (hbyz_high : (xs.filter (fun x => decide (U < x))).length ≤ f)
    (hf : 2 * f < xs.length) :
    ∀ y ∈ trimmedSlice xs f, L ≤ y ∧ y ≤ U := by
  intro y hy
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  have hj_len : j < xs.length - 2 * f := by
    rw [trimmedSlice_length xs f hf] at hj
    exact hj
  have hget : (trimmedSlice xs f)[j]'hj = xs[f + j]'(by omega) := by
    simp only [trimmedSlice, List.getElem_take, List.getElem_drop]
  rw [hget]
  constructor
  · exact sorted_lower_bound_after_trim xs L f (f + j) hsort hbyz_low (by omega) (by omega)
  · exact sorted_upper_bound_before_trim xs U f (f + j) hsort hbyz_high (by omega)

/-- Median breakdown bound (`f < n / 2`): for any sorted vector of length
    `n > 2 * f`, the coordinate-wise median `xs[n / 2]` lies strictly within
    the honest interval `[L, U]`. -/
theorem median_in_honest_hull (xs : List Int) (L U : Int) (f : Nat)
    (hsort : xs.Pairwise (· ≤ ·))
    (hbyz_low : (xs.filter (fun x => decide (x < L))).length ≤ f)
    (hbyz_high : (xs.filter (fun x => decide (U < x))).length ≤ f)
    (hf : 2 * f < xs.length) :
    L ≤ xs[xs.length / 2]'(by omega) ∧ xs[xs.length / 2]'(by omega) ≤ U := by
  constructor
  · exact sorted_lower_bound_after_trim xs L f (xs.length / 2) hsort hbyz_low (by omega) (by omega)
  · exact sorted_upper_bound_before_trim xs U f (xs.length / 2) hsort hbyz_high (by omega)

/-- Sum of bounded integers lies in `[L * len, U * len]`. -/
theorem sum_bounds_of_mem_interval : ∀ (ys : List Int) (L U : Int),
    (∀ y ∈ ys, L ≤ y ∧ y ≤ U) →
    L * (ys.length : Int) ≤ ys.sum ∧ ys.sum ≤ U * (ys.length : Int)
  | [], L, U, _ => by simp
  | y :: ys, L, U, h => by
      have hy := h y (by simp)
      have ih := sum_bounds_of_mem_interval ys L U (fun z hz => h z (by simp [hz]))
      simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith

/-- Coordinate-wise trimmed mean (floor division of trimmed sum by count). -/
def trimmedMean (xs : List Int) (f : Nat) : Int :=
  let ts := trimmedSlice xs f
  ts.sum / (ts.length : Int)

/-- Trimmed-mean Byzantine robustness: when `2 * f < n`, the trimmed mean
    is guaranteed to lie inside `[L, U]` regardless of arbitrary Byzantine
    outliers. -/
theorem trimmed_mean_in_honest_hull (xs : List Int) (L U : Int) (f : Nat)
    (hsort : xs.Pairwise (· ≤ ·))
    (hbyz_low : (xs.filter (fun x => decide (x < L))).length ≤ f)
    (hbyz_high : (xs.filter (fun x => decide (U < x))).length ≤ f)
    (hf : 2 * f < xs.length) :
    L ≤ trimmedMean xs f ∧ trimmedMean xs f ≤ U := by
  unfold trimmedMean
  set ts := trimmedSlice xs f
  have hlen_nat : ts.length = xs.length - 2 * f := trimmedSlice_length xs f hf
  have hlen_pos : (0 : Int) < (ts.length : Int) := by omega
  have hmem := trimmed_slice_in_honest_hull xs L U f hsort hbyz_low hbyz_high hf
  obtain ⟨hlo, hhi⟩ := sum_bounds_of_mem_interval ts L U hmem
  constructor
  · exact (Int.le_ediv_iff_mul_le hlen_pos).mpr hlo
  · change ts.sum / (ts.length : Int) ≤ U
    by_contra hgt
    push_neg at hgt
    have hge : U + 1 ≤ ts.sum / (ts.length : Int) := by omega
    have hmul := (Int.le_ediv_iff_mul_le hlen_pos).mp hge
    nlinarith

/-! ## 2. Multi-Krum Quorum Safety (`3f < n`) -/

/-- Under `3 * f < n`, any quorum of size `n - f` contains strictly more than `f`
    honest clients (strict honest majority inside every selected Multi-Krum set). -/
theorem multikrum_quorum_honest_majority (n f : Nat)
    (h_bft : 3 * f < n)
    (Q B : Finset Nat)
    (hQ_card : Q.card ≥ n - f)
    (hB_card : B.card ≤ f) :
    (Q \ B).card > f := by
  have hsdiff : Q.card - B.card ≤ (Q \ B).card := Finset.le_card_sdiff B Q
  omega

/-- Under `3 * f < n`, any two Multi-Krum `(n - f)`-quorums overlap in strictly
    more than `f` clients, hence share at least one honest client. -/
theorem multikrum_quorums_share_honest (n f : Nat)
    (h_bft : 3 * f < n)
    (Q₁ Q₂ B : Finset Nat)
    (hQ₁_sub : Q₁ ⊆ Finset.range n)
    (hQ₂_sub : Q₂ ⊆ Finset.range n)
    (hQ₁_card : Q₁.card ≥ n - f)
    (hQ₂_card : Q₂.card ≥ n - f)
    (hB_card : B.card ≤ f) :
    ∃ v ∈ Q₁ ∩ Q₂, v ∉ B := by
  have h_ie := Finset.card_union_add_card_inter Q₁ Q₂
  have h_union_le : (Q₁ ∪ Q₂).card ≤ n := by
    have := Finset.card_le_card (Finset.union_subset hQ₁_sub hQ₂_sub)
    rwa [Finset.card_range] at this
  have h_inter_gt : B.card < (Q₁ ∩ Q₂).card := by omega
  have h_sdiff_pos : 0 < ((Q₁ ∩ Q₂) \ B).card := by
    have := Finset.le_card_sdiff B (Q₁ ∩ Q₂)
    omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h_sdiff_pos
  rw [Finset.mem_sdiff] at hv
  exact ⟨v, hv.1, hv.2⟩

/-! ## 3. Pairwise Additive Masking Cancellation (Secure Aggregation) -/

/-- The double sum of any antisymmetric pairwise mask matrix `m i j = -m j i`
    over a finite client set `Fin n` vanishes identically. -/
theorem antisymmetric_double_sum_zero {n : Nat} (m : Fin n → Fin n → Int)
    (h_anti : ∀ i j : Fin n, m i j = -m j i) :
    ∑ i : Fin n, ∑ j : Fin n, m i j = 0 := by
  set S : Int := ∑ i : Fin n, ∑ j : Fin n, m i j
  have hswap : S = ∑ i : Fin n, ∑ j : Fin n, m j i := by
    simpa [S] using Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin n))) (f := m)
  have h2S : S + S = 0 := by
    calc S + S
        = (∑ i : Fin n, ∑ j : Fin n, m i j) + (∑ i : Fin n, ∑ j : Fin n, m j i) := by
          conv_rhs => rw [← hswap]
      _ = ∑ i : Fin n, ((∑ j : Fin n, m i j) + (∑ j : Fin n, m j i)) := by
          rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin n, ∑ j : Fin n, (m i j + m j i) := by
          congr 1; ext i; rw [← Finset.sum_add_distrib]
      _ = ∑ i : Fin n, ∑ j : Fin n, (0 : Int) := by
          congr 1; ext i; congr 1; ext j
          rw [h_anti i j]; omega
      _ = 0 := by simp
  omega

/-- Secure aggregation exactness: when each client `i` uploads its masked update
    `x i + ∑ j, m i j` using pairwise antisymmetric masks `m i j = -m j i`,
    the server's sum recovers the exact plaintext aggregate `∑ i, x i`. -/
theorem pairwise_masking_cancels {n : Nat} (x : Fin n → Int)
    (m : Fin n → Fin n → Int)
    (h_anti : ∀ i j : Fin n, m i j = -m j i) :
    ∑ i : Fin n, (x i + ∑ j : Fin n, m i j) = ∑ i : Fin n, x i := by
  rw [Finset.sum_add_distrib, antisymmetric_double_sum_zero m h_anti, add_zero]

end Zoo.DsoByzantineRobustness
