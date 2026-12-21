/-
  Authors: Antje Worring, Zoo Labs Foundation Research

  End-to-End Emission Conservation & Supply Cap

  Formal verification of Zoo token emission bounds, geometric & halving
  asymptotic supply caps, proportional epoch reward conservation under
  integer floor division, and slashing burn invariants without underflow.

  Maps to:
  - HIP-0096: Proof-of-Inference Emission & Economics
  - HIP-1472: On-Chain Emission Enforcement
  - proof-of-inference-emission.tex
  - thinking-chains-soundness.tex
-/

import Mathlib.Data.Nat.Defs
import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace Zoo.EmissionConservation

/-! ## 1. Reserve-Coupled Geometric Decay Emission -/

/-- Emission parameters for a capped supply schedule. -/
structure EmissionSchedule where
  maxSupply : Nat
  /-- Divisor `k ≥ 1` controlling epoch release fraction `reserve / k`. -/
  decayDivisor : Nat
  h_div_pos : decayDivisor ≥ 1

/-- Epoch emission drawn from remaining unminted reserve. -/
def epochEmit (sched : EmissionSchedule) (reserve : Nat) : Nat :=
  reserve / sched.decayDivisor

/-- Remaining unminted reserve after `t` epochs. -/
def reserveAt (sched : EmissionSchedule) : Nat → Nat
  | 0 => sched.maxSupply
  | t + 1 =>
      let r := reserveAt sched t
      r - epochEmit sched r

/-- Cumulative emitted supply after `t` epochs. -/
def totalEmitted (sched : EmissionSchedule) : Nat → Nat
  | 0 => 0
  | t + 1 => totalEmitted sched t + epochEmit sched (reserveAt sched t)

/-- Each epoch emits at most the remaining reserve. -/
theorem epoch_emit_le_reserve (sched : EmissionSchedule) (r : Nat) :
    epochEmit sched r ≤ r := by
  unfold epochEmit
  exact Nat.div_le_self r sched.decayDivisor

/-- Exact supply conservation: at every epoch `t`, unminted reserve plus
    cumulative emitted supply equals `maxSupply`. -/
theorem reserve_plus_emitted_conserved (sched : EmissionSchedule) :
    ∀ t : Nat, reserveAt sched t + totalEmitted sched t = sched.maxSupply
  | 0 => by simp [reserveAt, totalEmitted]
  | t + 1 => by
      have ih := reserve_plus_emitted_conserved sched t
      have hle := epoch_emit_le_reserve sched (reserveAt sched t)
      simp only [reserveAt, totalEmitted]
      omega

/-- Asymptotic finite supply cap: cumulative emitted supply NEVER exceeds
    `maxSupply` at any epoch `t`. -/
theorem total_emitted_le_max_supply (sched : EmissionSchedule) (t : Nat) :
    totalEmitted sched t ≤ sched.maxSupply := by
  have h := reserve_plus_emitted_conserved sched t
  omega

/-- Remaining reserve is monotonically non-increasing across epochs. -/
theorem reserve_monotone_dec (sched : EmissionSchedule) (t : Nat) :
    reserveAt sched (t + 1) ≤ reserveAt sched t := by
  simp only [reserveAt]
  exact Nat.sub_le _ _

/-- Cumulative emitted supply is monotonically non-decreasing across epochs. -/
theorem total_emitted_monotone (sched : EmissionSchedule) :
    ∀ t₁ t₂ : Nat, t₁ ≤ t₂ → totalEmitted sched t₁ ≤ totalEmitted sched t₂ := by
  intro t₁ t₂ hle
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero => simp
  | succ k ih =>
      have hstep : totalEmitted sched (t₁ + k) ≤ totalEmitted sched (t₁ + k + 1) := by
        simp only [totalEmitted]
        omega
      have heq : t₁ + (k + 1) = t₁ + k + 1 := by omega
      rw [heq]
      exact le_trans (ih (by omega)) hstep

/-- Per-epoch emission is monotonically non-increasing across epochs. -/
theorem epoch_emission_nonincreasing (sched : EmissionSchedule) (t : Nat) :
    epochEmit sched (reserveAt sched (t + 1)) ≤ epochEmit sched (reserveAt sched t) := by
  unfold epochEmit
  exact Nat.div_le_div_right (reserve_monotone_dec sched t)

/-- Whenever remaining reserve is at least `decayDivisor`, cumulative emission
    strictly increases in the next epoch. -/
theorem emission_strictly_increases_while_funded (sched : EmissionSchedule) (t : Nat)
    (h_funded : reserveAt sched t ≥ sched.decayDivisor) :
    totalEmitted sched (t + 1) > totalEmitted sched t := by
  simp only [totalEmitted, epochEmit]
  have hpos : 0 < reserveAt sched t / sched.decayDivisor :=
    Nat.div_pos h_funded sched.h_div_pos
  omega

/-! ## 2. Halving Schedule Supply Cap -/

/-- Cumulative halving emission over `t` epochs: `∑_{e=0}^{t-1} base / 2^(e+1)`. -/
def halvingTotal (base : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => halvingTotal base t + base / 2 ^ (t + 1)

/-- Halving per-epoch emission is monotonically non-increasing. -/
theorem halving_emission_monotone (base e : Nat) :
    base / 2 ^ (e + 2) ≤ base / 2 ^ (e + 1) := by
  apply Nat.div_le_div_left
  · have : 2 ^ (e + 2) = 2 ^ (e + 1) * 2 := by ring
    omega
  · positivity

/-- Exact inductive bound: `halvingTotal base t + base / 2^t ≤ base` for all `t`. -/
theorem halving_total_plus_tail_le (base : Nat) :
    ∀ t : Nat, halvingTotal base t + base / 2 ^ t ≤ base
  | 0 => by simp [halvingTotal]
  | t + 1 => by
      have ih := halving_total_plus_tail_le base t
      have hhalf : base / 2 ^ (t + 1) + base / 2 ^ (t + 1) ≤ base / 2 ^ t := by
        have hpow : 2 ^ (t + 1) = 2 ^ t * 2 := by ring
        rw [hpow, ← Nat.div_div_eq_div_mul]
        omega
      simp only [halvingTotal]
      omega

/-- Finite asymptotic cap for halving emission: `halvingTotal base t ≤ base`
    for all epochs `t`. -/
theorem halving_total_capped (base t : Nat) :
    halvingTotal base t ≤ base :=
  le_trans (Nat.le_add_right _ _) (halving_total_plus_tail_le base t)

/-! ## 3. Proportional Epoch Reward Conservation -/

/-- Floor-rounded proportional reward for work weight `w` out of `totalWeight`. -/
def proRataReward (budget totalWeight w : Nat) : Nat :=
  if totalWeight = 0 then 0 else budget * w / totalWeight

/-- Key floor-division sum lemma: summing `budget * w_i / W` multiplied by `W`
    never exceeds `budget * (∑ w_i)`. -/
theorem pro_rata_sum_mul_le (budget W : Nat) :
    ∀ (weights : List Nat),
      (weights.map (fun w => budget * w / W)).sum * W ≤ budget * weights.sum
  | [] => by simp
  | w :: ws => by
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
      have hhead : budget * w / W * W ≤ budget * w := Nat.div_mul_le_self (budget * w) W
      have ih := pro_rata_sum_mul_le budget W ws
      omega

/-- Proportional reward conservation: total rewards distributed across all
    contributors in an epoch NEVER exceed `epochBudget` (integer floor rounding
    can leave dust, never over-mint). -/
theorem proportional_rewards_conserved (budget : Nat) (weights : List Nat) :
    (weights.map (proRataReward budget weights.sum)).sum ≤ budget := by
  by_cases hW : weights.sum = 0
  · rw [hW]
    have hzero : (weights.map (proRataReward budget 0)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      simp only [List.mem_map, proRataReward, ite_true] at hx
      obtain ⟨_, _, rfl⟩ := hx
      rfl
    omega
  · have hpos : 0 < weights.sum := Nat.pos_of_ne_zero hW
    have hmap : weights.map (proRataReward budget weights.sum) =
        weights.map (fun w => budget * w / weights.sum) := by
      apply List.map_congr_left
      intro w _
      simp [proRataReward, hW]
    rw [hmap]
    have hmul := pro_rata_sum_mul_le budget weights.sum weights
    exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Higher verified work weight receives at least as much epoch reward. -/
theorem pro_rata_monotone (budget W w₁ w₂ : Nat) (hle : w₁ ≤ w₂) :
    proRataReward budget W w₁ ≤ proRataReward budget W w₂ := by
  unfold proRataReward
  split
  · exact Nat.le_refl 0
  · exact Nat.div_le_div_right (Nat.mul_le_mul_left budget hle)

/-! ## 4. Slashing Burn Supply Conservation (No Underflow) -/

/-- On-chain token supply accounting state with minted/burned invariant. -/
structure SupplyState where
  minted : Nat
  burned : Nat
  maxSupply : Nat
  h_burned_le : burned ≤ minted
  h_minted_le : minted ≤ maxSupply

/-- Circulating supply equals `minted - burned`. -/
def SupplyState.circulating (s : SupplyState) : Nat :=
  s.minted - s.burned

/-- Slash and burn `amount` tokens (clamped to current circulating supply to
    prevent underflow). -/
def burnSupply (s : SupplyState) (amount : Nat) : SupplyState :=
  let actual := min amount s.circulating
  { minted := s.minted
  , burned := s.burned + actual
  , maxSupply := s.maxSupply
  , h_burned_le := by
      have hb := s.h_burned_le
      have hle : actual ≤ s.minted - s.burned := Nat.min_le_right amount s.circulating
      omega
  , h_minted_le := s.h_minted_le }

/-- Slashing burn strictly reduces circulating supply whenever both `amount > 0`
    and `s.circulating > 0`. -/
theorem burn_strictly_reduces_circulating (s : SupplyState) (amount : Nat)
    (h_amt : 0 < amount)
    (h_circ : 0 < s.circulating) :
    (burnSupply s amount).circulating < s.circulating := by
  unfold burnSupply SupplyState.circulating at *
  dsimp only
  omega

/-- Slashing burn never causes underflow and satisfies exact conservation
    `circulating_after + actual_burned = circulating_before`. -/
theorem burn_exact_conservation (s : SupplyState) (amount : Nat) :
    (burnSupply s amount).circulating + min amount s.circulating = s.circulating := by
  simp only [burnSupply, SupplyState.circulating]
  have hb := s.h_burned_le
  omega

/-- Circulating supply is always bounded by `maxSupply`. -/
theorem circulating_le_max_supply (s : SupplyState) :
    s.circulating ≤ s.maxSupply := by
  simp only [SupplyState.circulating]
  have hm := s.h_minted_le
  omega

end Zoo.EmissionConservation
