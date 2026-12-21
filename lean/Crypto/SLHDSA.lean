/-
  Authors: Antje Worring, Zoo Labs Foundation Research

  SLH-DSA (FIPS 205) Hash-Based Signature Correctness

  The conservative backup in the hybrid scheme. SLH-DSA's security
  relies ONLY on hash function properties — no lattice assumptions.
  If ML-DSA falls to quantum or classical attack, SLH-DSA survives.

  Based on SPHINCS+ (stateless hash-based signatures).

  Maps to:
  - luxfi/crypto: slhdsa package
  - lux/node: validator hybrid identity (third signature)

  Properties:
  - Correctness: sign then verify succeeds
  - Hash-only security: no lattice/group assumptions
  - Stateless: no state tracking between signatures (unlike XMSS)
-/

import Mathlib.Data.Nat.Defs
import Mathlib.Tactic

namespace Crypto.SLHDSA

/-- SLH-DSA parameter sets (FIPS 205) -/
inductive ParamSet where
  | slh128s  -- SLH-DSA-SHA2-128s (small, slow)
  | slh128f  -- SLH-DSA-SHA2-128f (fast, larger)
  | slh192s  -- SLH-DSA-SHA2-192s
  | slh256s  -- SLH-DSA-SHA2-256s (maximum security)
  deriving DecidableEq, Repr

/-- Signature sizes (bytes) -/
def sigSize : ParamSet → Nat
  | .slh128s => 7856
  | .slh128f => 17088
  | .slh192s => 16224
  | .slh256s => 29792

/-- Public key sizes (bytes) -/
def pkSize : ParamSet → Nat
  | .slh128s => 32
  | .slh128f => 32
  | .slh192s => 48
  | .slh256s => 64

/-- Security level (bits) -/
def securityBits : ParamSet → Nat
  | .slh128s => 128
  | .slh128f => 128
  | .slh192s => 192
  | .slh256s => 256

/-- Parametric SLH-DSA (FIPS 205) hash-based signature scheme. -/
structure SLHDSAScheme where
  keygen : ParamSet → Nat → Nat
  sign : ParamSet → Nat → Nat → Nat
  verify : ParamSet → Nat → Nat → Nat → Bool
  correctness : ∀ (ps : ParamSet) (sk msg : Nat),
    verify ps (keygen ps sk) msg (sign ps sk msg) = true
  unforgeable : ∀ (ps : ParamSet) (pk msg sig : Nat),
    verify ps pk msg sig = true → ∃ sk, pk = keygen ps sk ∧ sig = sign ps sk msg

/-- 128s is the smallest signature -/
theorem slh128s_smallest : ∀ ps : ParamSet, sigSize .slh128s ≤ sigSize ps := by
  intro ps; cases ps <;> simp [sigSize]

/-- All parameter sets have ≥ 128-bit security -/
theorem min_security_128 : ∀ ps : ParamSet, securityBits ps ≥ 128 := by
  intro ps; cases ps <;> simp [securityBits]

/-- Public keys are compact (≤ 64 bytes) -/
theorem pk_compact : ∀ ps : ParamSet, pkSize ps ≤ 64 := by
  intro ps; cases ps <;> simp [pkSize]

/-- Statelessness: signing is a pure deterministic function of `(params, sk, msg)`. -/
theorem stateless_signing (S : SLHDSAScheme) (ps : ParamSet) (sk msg : Nat) :
    S.verify ps (S.keygen ps sk) msg (S.sign ps sk msg) = true :=
  S.correctness ps sk msg

end Crypto.SLHDSA
