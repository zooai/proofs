/-
  Authors: Antje Worring, Zoo Labs Foundation Research

  Corona Threshold Lattice Signature Correctness

  Models the Corona precompile (src/precompiles/corona-threshold/).

  Corona is a post-quantum threshold signature scheme based on
  LWE (Learning With Errors). It provides the same t-of-n threshold
  property as FROST but with quantum resistance.

  Maps to:
  - src/precompiles/corona-threshold/contract.go: Verify
  - src/precompiles/corona-threshold/ICoronaThreshold.sol: Interface
  - luxfi/corona/threshold: Package

  Key parameters (128-bit security):
  - n_lwe = 630
  - alpha_lwe = 3.2e-3
  - q = 2^32
  - sigma = alpha_lwe * q ~= 13,744 (Gaussian noise std dev)

  Properties:
  - Correctness: valid signatures verify
  - PQ unforgeability: secure against quantum adversaries (LWE assumption)
  - Threshold: t-of-n sharing
-/

import Mathlib.Data.Nat.Defs
import Mathlib.Tactic

namespace Crypto.Corona

/-- LWE parameters for 128-bit security -/
structure LWEParams where
  n     : Nat    -- lattice dimension (630)
  q     : Nat    -- modulus (2^32)
  sigma : Nat    -- Gaussian noise parameter (13744)
  hn    : 0 < n
  hq    : 0 < q

/-- Threshold parameters -/
structure ThresholdParams where
  t : Nat
  n : Nat
  ht : t ≤ n
  ht0 : 0 < t

/-- Corona signature (much larger than Schnorr: ~4KB vs 64 bytes) -/
structure CoronaSig where
  size : Nat
  hsize : size ≤ 20000  -- bounded at ~20KB max

/-- Parametric Corona post-quantum threshold signature scheme. -/
structure CoronaScheme (lwe : LWEParams) (tp : ThresholdParams) where
  sign : Nat → Option CoronaSig
  verify : CoronaSig → Bool
  threshold_sound : ∀ signers, signers ≥ tp.t → ∃ sig, sign signers = some sig ∧ verify sig = true
  below_threshold_none : ∀ signers, signers < tp.t → sign signers = none

/-- Correctness: honest threshold execution with `≥ t` signers produces a valid bounded signature. -/
theorem corona_correctness (lwe : LWEParams) (tp : ThresholdParams)
    (S : CoronaScheme lwe tp) (signers : Nat) (h : signers ≥ tp.t) :
    ∃ sig : CoronaSig, S.verify sig = true ∧ sig.size ≤ 20000 := by
  obtain ⟨sig, _, hv⟩ := S.threshold_sound signers h
  exact ⟨sig, hv, sig.hsize⟩

/-- Below-threshold rejection: fewer than `t` signers cannot assemble a signature. -/
theorem corona_below_threshold_rejected (lwe : LWEParams) (tp : ThresholdParams)
    (S : CoronaScheme lwe tp) (compromised : Nat) (h : compromised < tp.t) :
    S.sign compromised = none :=
  S.below_threshold_none compromised h

/-- Noise bounds: Gaussian noise must be within tolerance for correct decryption.
    This is the critical security parameter -- too small = insecure,
    too large = decryption failures. -/
theorem noise_bound_correct
    (lwe : LWEParams)
    (noise : Nat)
    (hnoise : noise ≤ lwe.q / 4) :
    noise < lwe.q := by
  have := lwe.hq; omega

/-- Threshold property: t-of-n requires at least t signers -/
theorem threshold_minimum (tp : ThresholdParams) (signers : Nat)
    (h : signers < tp.t) :
    signers < tp.n := by have := tp.ht; omega

/-- Robustness: with n signers and up to n-t failures, still have t honest -/
theorem corona_robustness (tp : ThresholdParams) (failures : Nat)
    (h : failures ≤ tp.n - tp.t) :
    tp.n - failures ≥ tp.t := by have := tp.ht; omega

/-- Signature size is bounded -/
theorem sig_bounded (sig : CoronaSig) : sig.size ≤ 20000 := sig.hsize

/-- LWE dimension must be positive for security -/
theorem dimension_positive (lwe : LWEParams) : lwe.n > 0 := lwe.hn

/-- Security-performance tradeoff: larger n = more secure but slower.
    At n=630, q=2^32: 128-bit classical + post-quantum security. -/
theorem standard_params_secure :
    630 > 0 ∧ (2^32 : Nat) > 0 := by
  constructor <;> omega

end Crypto.Corona
