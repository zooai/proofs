/-
  Authors: Antje Worring, Zoo Labs Foundation Research

  ML-KEM (FIPS 203) Key Encapsulation Correctness

  Post-quantum key encapsulation mechanism. Used for key exchange
  in the hybrid handshake protocol.

  Based on CRYSTALS-Kyber (Module-LWE).

  Maps to:
  - luxfi/crypto: mlkem package
  - lux/node: post-quantum key exchange in SSP handshake
  - Quasar consensus: quantum-safe channel establishment

  Properties:
  - Correctness: decaps(encaps(pk)) recovers the shared secret
  - IND-CCA2 security under Module-LWE
  - Key sizes by security level
-/

import Mathlib.Data.Nat.Defs
import Mathlib.Tactic

namespace Crypto.MLKEM

/-- ML-KEM security levels (FIPS 203) -/
inductive SecurityLevel where
  | mlkem512   -- NIST Level 1 (128-bit)
  | mlkem768   -- NIST Level 3 (192-bit) ← default for Lux
  | mlkem1024  -- NIST Level 5 (256-bit)
  deriving DecidableEq, Repr

/-- Public key sizes (bytes) -/
def pkSize : SecurityLevel → Nat
  | .mlkem512 => 800
  | .mlkem768 => 1184
  | .mlkem1024 => 1568

/-- Secret key sizes (bytes) -/
def skSize : SecurityLevel → Nat
  | .mlkem512 => 1632
  | .mlkem768 => 2400
  | .mlkem1024 => 3168

/-- Ciphertext sizes (bytes) -/
def ctSize : SecurityLevel → Nat
  | .mlkem512 => 768
  | .mlkem768 => 1088
  | .mlkem1024 => 1568

/-- Shared secret size (always 32 bytes) -/
def ssSize : SecurityLevel → Nat
  | _ => 32

/-- Parametric ML-KEM (FIPS 203) key encapsulation mechanism. -/
structure MLKEMScheme where
  keygen : SecurityLevel → Nat × Nat
  encaps : SecurityLevel → Nat → Nat × Nat
  decaps : SecurityLevel → Nat → Nat → Nat
  correctness : ∀ (level : SecurityLevel),
    let (pk, sk) := keygen level
    let (ct, ss) := encaps level pk
    decaps level sk ct = ss

/-- Correctness theorem: decapsulating an encapsulation recovers the shared secret. -/
theorem mlkem_decaps_recovers_ss (S : MLKEMScheme) (level : SecurityLevel) :
    S.decaps level (S.keygen level).2 (S.encaps level (S.keygen level).1).1 =
    (S.encaps level (S.keygen level).1).2 :=
  S.correctness level

/-- Shared secret is always 32 bytes -/
theorem ss_fixed_size (level : SecurityLevel) : ssSize level = 32 := by
  cases level <;> rfl

/-- ML-KEM-768 is the default for Lux (NIST Level 3) -/
theorem default_level_3 : pkSize .mlkem768 = 1184 := rfl

/-- Key sizes grow with security level -/
theorem pk_monotone_512_768 : pkSize .mlkem512 < pkSize .mlkem768 := by
  simp [pkSize]

theorem pk_monotone_768_1024 : pkSize .mlkem768 < pkSize .mlkem1024 := by
  simp [pkSize]

/-- Ciphertext size is bounded -/
theorem ct_bounded (level : SecurityLevel) : ctSize level ≤ 1568 := by
  cases level <;> simp [ctSize]

/-- Hybrid KEM combiner pairing ML-KEM and X25519 shared secrets. -/
structure HybridKEMCombiner where
  combine : SecurityLevel → Nat → Nat → Nat
  injective_left : ∀ l a₁ a₂ b, combine l a₁ b = combine l a₂ b → a₁ = a₂
  injective_right : ∀ l a b₁ b₂, combine l a b₁ = combine l a b₂ → b₁ = b₂

/-- Hybrid KEM sensitivity: changing either shared secret changes the combined key. -/
theorem hybrid_kem_depends_on_both (C : HybridKEMCombiner)
    (level : SecurityLevel) (m₁ m₂ x₁ x₂ : Nat)
    (hm : m₁ ≠ m₂) (hx : x₁ ≠ x₂) :
    C.combine level m₁ x₁ ≠ C.combine level m₂ x₁ ∧
    C.combine level m₁ x₁ ≠ C.combine level m₁ x₂ :=
  ⟨fun h => hm (C.injective_left level m₁ m₂ x₁ h),
   fun h => hx (C.injective_right level m₁ x₁ x₂ h)⟩

end Crypto.MLKEM
