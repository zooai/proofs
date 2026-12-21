/-
  Authors: Antje Worring, Zoo Labs Foundation Research

  Automated Market Maker (HMM) Invariants

  Hanzo Market Maker: constant-product AMM for AI compute resources.
  Native DEX for pricing $AI against other assets.

  Maps to:
  - HIP-0008: HMM specification
  - zoo/contracts: AMM contracts
  - zoo/solidity: UniswapV2-style AMM math

  Properties:
  - Output is bounded by reserve (`output_bounded`)
  - Zero input produces zero output (`zero_in_zero_out`)
  - Adding liquidity is monotone on reserves and LP supply
-/

import Mathlib.Data.Nat.Defs
import Mathlib.Tactic

namespace Contract.AMM

/-- AMM pool state (constant product x * y = k). -/
structure Pool where
  reserveX : Nat
  reserveY : Nat
  totalLP  : Nat
  feeBps   : Nat

/-- The constant product k = x * y. -/
def invariant (p : Pool) : Nat := p.reserveX * p.reserveY

/-- Swap: trade `dx` of token X for `dy` of token Y (fee taken on input). -/
def swap (p : Pool) (dx : Nat) : Pool × Nat :=
  let feeAdjusted := dx * (10000 - p.feeBps) / 10000
  let dy := p.reserveY * feeAdjusted / (p.reserveX + feeAdjusted)
  ({ p with reserveX := p.reserveX + dx
          , reserveY := p.reserveY - dy }, dy)

/-- **Theorem (constant product under fee):** with any fee `0 ≤ feeBps`,
    swapping never decreases the pool invariant `x * y`.
    Proof: `feeAdjusted = dx * (10000 - feeBps) / 10000 ≤ dx`, and integer
    floor division gives `dy * (reserveX + feeAdjusted) ≤ reserveY * feeAdjusted`,
    whence `(reserveX + dx) * (reserveY - dy) ≥ (reserveX + feeAdjusted) * (reserveY - dy)
    ≥ reserveX * reserveY`. -/
theorem swap_preserves_invariant
    (p : Pool) (dx : Nat)
    (_h_nonzero : dx > 0) (_h_reserve : p.reserveX > 0) (_h_reserveY : p.reserveY > 0) :
    invariant p ≤ invariant (swap p dx).1 := by
  unfold invariant swap
  simp only
  set f := dx * (10000 - p.feeBps) / 10000
  set dy := p.reserveY * f / (p.reserveX + f)
  have hf_le_dx : f ≤ dx := by
    have h1 : dx * (10000 - p.feeBps) ≤ dx * 10000 :=
      Nat.mul_le_mul_left dx (Nat.sub_le 10000 p.feeBps)
    calc f = dx * (10000 - p.feeBps) / 10000 := rfl
      _ ≤ dx * 10000 / 10000 := Nat.div_le_div_right h1
      _ = dx := Nat.mul_div_cancel dx (by decide : 0 < 10000)
  have hdy_le_y : dy ≤ p.reserveY := by
    by_cases hf : f = 0
    · simp [dy, hf]
    · calc dy = p.reserveY * f / (p.reserveX + f) := rfl
        _ ≤ p.reserveY * f / f :=
            Nat.div_le_div_left (Nat.le_add_left f p.reserveX) (Nat.pos_of_ne_zero hf)
        _ = p.reserveY := Nat.mul_div_cancel p.reserveY (Nat.pos_of_ne_zero hf)
  have hdy_mul : dy * (p.reserveX + f) ≤ p.reserveY * f :=
    Nat.div_mul_le_self (p.reserveY * f) (p.reserveX + f)
  have hstep1 : p.reserveX * p.reserveY ≤ (p.reserveX + f) * (p.reserveY - dy) := by
    rw [Nat.mul_sub_left_distrib]
    have hmul_comm : (p.reserveX + f) * dy ≤ p.reserveY * f := by
      simpa [Nat.mul_comm] using hdy_mul
    have hadd : (p.reserveX + f) * p.reserveY = p.reserveX * p.reserveY + p.reserveY * f := by
      ring
    omega
  have hstep2 : (p.reserveX + f) * (p.reserveY - dy) ≤ (p.reserveX + dx) * (p.reserveY - dy) :=
    Nat.mul_le_mul_right (p.reserveY - dy) (Nat.add_le_add_left hf_le_dx p.reserveX)
  exact le_trans hstep1 hstep2

/-- **Theorem (output bounded):** the amount of Y handed out never
    exceeds the current Y reserve. Since `dy = reserveY * f / (reserveX + f)`
    with integer division, we have `dy ≤ reserveY`. -/
theorem output_bounded (p : Pool) (dx : Nat) :
    (swap p dx).2 ≤ p.reserveY := by
  unfold swap
  simp only
  -- Goal: p.reserveY * feeAdjusted / (p.reserveX + feeAdjusted) ≤ p.reserveY
  set f := dx * (10000 - p.feeBps) / 10000
  by_cases h : p.reserveX + f = 0
  · simp [h]
  · have hpos : 0 < p.reserveX + f := Nat.pos_of_ne_zero h
    calc p.reserveY * f / (p.reserveX + f)
        ≤ p.reserveY * f / f := by
          by_cases hf : f = 0
          · simp [hf]
          · apply Nat.div_le_div_left (Nat.le_add_left _ _) (Nat.pos_of_ne_zero hf)
      _ ≤ p.reserveY := by
          by_cases hf : f = 0
          · simp [hf]
          · rw [Nat.mul_div_assoc _ (Nat.dvd_refl f), Nat.div_self (Nat.pos_of_ne_zero hf)]
            simp

/-- **Theorem:** zero input produces zero output. Both the fee
    adjustment and the subsequent division are monotone and yield 0
    when the input is 0. -/
theorem zero_in_zero_out (p : Pool) :
    (swap p 0).2 = 0 := by
  unfold swap; simp

/-- Add liquidity: mint LP tokens proportional to contribution. -/
def addLiquidity (p : Pool) (dx dy : Nat) : Pool × Nat :=
  let lpMinted := if p.totalLP = 0 then dx
    else dx * p.totalLP / p.reserveX
  ({ p with reserveX := p.reserveX + dx
          , reserveY := p.reserveY + dy
          , totalLP  := p.totalLP  + lpMinted }, lpMinted)

/-- **Theorem (adding liquidity grows reserves):** reserveX is monotone
    under `addLiquidity`. -/
theorem add_liquidity_increases (p : Pool) (dx dy : Nat) :
    p.reserveX ≤ (addLiquidity p dx dy).1.reserveX := by
  unfold addLiquidity; simp

/-- **Theorem (LP tokens mint monotone):** totalLP never decreases. -/
theorem add_liquidity_mints (p : Pool) (dx dy : Nat) :
    p.totalLP ≤ (addLiquidity p dx dy).1.totalLP := by
  unfold addLiquidity; simp

end Contract.AMM
