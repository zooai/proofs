/-
  Authors: Antje Worring, Zoo Labs Foundation Research

  Post-Quantum Hybrid Signature Correctness

  Models the hybrid signature scheme combining:
  - Ed25519 (classical, 32-byte keys)
  - ML-DSA-65 (FIPS 204, lattice-based, 1952-byte keys)
  - SLH-DSA-128s (FIPS 205, hash-based, 32-byte keys)

  The hybrid construction requires ALL three to verify.
  An attacker must break all three to forge — defense in depth.

  Maps to:
  - luxfi/crypto: hybrid package
  - lux/node: validator identity keys

  Properties:
  - Defense in depth: full verify ⟹ all three verify
  - Classical fallback: fast mode uses ed25519 + ML-DSA only
  - Hash-based backup: SLH-DSA protects if lattices fall
-/

import Mathlib.Data.Nat.Defs
import Mathlib.Tactic

namespace Crypto.Hybrid

/-- Parametric signature verifiers for the three hybrid primitives. -/
structure HybridVerifiers where
  ed25519_verify : Nat → Nat → Nat → Bool
  mldsa_verify : Nat → Nat → Nat → Bool
  slhdsa_verify : Nat → Nat → Nat → Bool

/-- Hybrid public key: classical + lattice + hash-based -/
structure HybridPK where
  ed25519 : Nat
  mldsa : Nat
  slhdsa : Nat

/-- Hybrid signature: one from each scheme -/
structure HybridSig where
  ed25519 : Nat
  mldsa : Nat
  slhdsa : Nat

/-- Verification modes -/
inductive VerifyMode where
  | fast       -- ed25519 + ML-DSA (performance)
  | full       -- all three (maximum security)
  | classical  -- ed25519 only (fallback)

/-- Fast verification: ed25519 ∧ ML-DSA -/
def verify_fast (V : HybridVerifiers) (pk : HybridPK) (msg : Nat) (sig : HybridSig) : Bool :=
  V.ed25519_verify pk.ed25519 msg sig.ed25519 &&
  V.mldsa_verify pk.mldsa msg sig.mldsa

/-- Full verification: ed25519 ∧ ML-DSA ∧ SLH-DSA -/
def verify_full (V : HybridVerifiers) (pk : HybridPK) (msg : Nat) (sig : HybridSig) : Bool :=
  V.ed25519_verify pk.ed25519 msg sig.ed25519 &&
  V.mldsa_verify pk.mldsa msg sig.mldsa &&
  V.slhdsa_verify pk.slhdsa msg sig.slhdsa

/-- Mode-selected verification -/
def verify (V : HybridVerifiers) (pk : HybridPK) (msg : Nat) (sig : HybridSig) (mode : VerifyMode) : Bool :=
  match mode with
  | .fast => verify_fast V pk msg sig
  | .full => verify_full V pk msg sig
  | .classical => V.ed25519_verify pk.ed25519 msg sig.ed25519

/-- DEFENSE IN DEPTH: Full verification requires all three schemes.
    An attacker must break ed25519 AND ML-DSA AND SLH-DSA. -/
theorem full_requires_all_three (V : HybridVerifiers) (pk : HybridPK) (msg : Nat) (sig : HybridSig)
    (h : verify_full V pk msg sig = true) :
    V.ed25519_verify pk.ed25519 msg sig.ed25519 = true ∧
    V.mldsa_verify pk.mldsa msg sig.mldsa = true ∧
    V.slhdsa_verify pk.slhdsa msg sig.slhdsa = true := by
  simp only [verify_full, Bool.and_eq_true] at h
  obtain ⟨h12, h3⟩ := h
  obtain ⟨h1, h2⟩ := h12
  exact ⟨h1, h2, h3⟩

/-- Fast mode requires both ed25519 and ML-DSA -/
theorem fast_requires_both (V : HybridVerifiers) (pk : HybridPK) (msg : Nat) (sig : HybridSig)
    (h : verify_fast V pk msg sig = true) :
    V.ed25519_verify pk.ed25519 msg sig.ed25519 = true ∧
    V.mldsa_verify pk.mldsa msg sig.mldsa = true := by
  simp only [verify_fast, Bool.and_eq_true] at h
  exact h

/-- Full implies fast: if all three verify, the fast pair certainly does -/
theorem full_implies_fast (V : HybridVerifiers) (pk : HybridPK) (msg : Nat) (sig : HybridSig)
    (h : verify_full V pk msg sig = true) :
    verify_fast V pk msg sig = true := by
  have ⟨h1, h2, _⟩ := full_requires_all_three V pk msg sig h
  simp [verify_fast, h1, h2]

/-- Full implies classical: if all three verify, ed25519 certainly does -/
theorem full_implies_classical (V : HybridVerifiers) (pk : HybridPK) (msg : Nat) (sig : HybridSig)
    (h : verify_full V pk msg sig = true) :
    verify V pk msg sig .classical = true := by
  have ⟨h1, _, _⟩ := full_requires_all_three V pk msg sig h
  simp [verify, h1]

end Crypto.Hybrid
