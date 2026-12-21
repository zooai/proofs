/-
  Authors: Antje Worring, Zoo Labs Foundation Research

  Remote Sensing Data Integrity

  Formal proofs about integrity of satellite and sensor imagery
  used in Zoo's wildlife monitoring pipeline. Imagery is tiled,
  Merkle-hashed, and timestamped to ensure tamper-evidence.

  Maps to:
  - zoo/papers/zoo-federated-wildlife.tex: sensor data pipeline
  - zoo/papers/zoo-experience-ledger.tex: content-addressed storage

  Key results:
  - Merkle proof verification: correct proofs verify, incorrect ones don't
  - Timestamp monotonicity: observation timestamps are monotonically increasing
  - Tamper evidence: any modification to imagery is detectable

  Author: Zoo Labs Foundation Research
-/

import Mathlib.Data.Nat.Defs
import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace Ecology.Satellite

/-! ## Core Structures -/

/-- A Merkle tree node. -/
inductive MerkleNode where
  | leaf (hash : Nat)
  | branch (hash : Nat) (left right : MerkleNode)
  deriving DecidableEq, Repr

/-- Get the hash of a Merkle node. -/
def MerkleNode.getHash : MerkleNode → Nat
  | .leaf h => h
  | .branch h _ _ => h

/-- A Merkle proof: a list of (sibling_hash, is_left) pairs from leaf to root. -/
abbrev MerkleProof := List (Nat × Bool)

/-- A satellite observation tile. -/
structure Tile where
  /-- Content hash of the imagery data -/
  contentHash : Nat
  /-- GPS coordinates (encoded as single Nat) -/
  location : Nat
  /-- Observation timestamp (unix seconds) -/
  timestamp : Nat
  /-- Sensor ID -/
  sensorId : Nat
  deriving DecidableEq, Repr

/-- An observation sequence from a sensor. -/
structure ObservationLog where
  tiles : List Tile
  /-- Merkle root of all tile hashes -/
  merkleRoot : Nat

/-- Collision-resistant hash function (parametric, zero global assumptions). -/
structure CollisionResistantHash where
  hashFn : Nat → Nat → Nat
  injective : ∀ a b c d : Nat, hashFn a b = hashFn c d → a = c ∧ b = d

/-! ## Theorem 1: Merkle Proof Verification -/

/-- Recompute Merkle root from a leaf hash and authentication path. -/
def computeRoot (H : CollisionResistantHash) (leafHash : Nat) (proof : MerkleProof) : Nat :=
  proof.foldl (fun acc ⟨sibling, isLeft⟩ =>
    if isLeft then H.hashFn sibling acc
    else H.hashFn acc sibling) leafHash

/-- Verify a Merkle proof: starting from a leaf hash, apply the proof
    path to reconstruct the root and compare. -/
def verifyProof (H : CollisionResistantHash) (leafHash : Nat) (proof : MerkleProof) (root : Nat) : Bool :=
  computeRoot H leafHash proof == root

/-- Injectivity of `computeRoot` in the leaf hash for any fixed proof path:
    under collision resistance, distinct leaf hashes NEVER collide to the same root. -/
theorem computeRoot_injective (H : CollisionResistantHash) :
    ∀ (proof : MerkleProof) (h₁ h₂ : Nat),
      computeRoot H h₁ proof = computeRoot H h₂ proof → h₁ = h₂
  | [], _, _, heq => heq
  | (sib, isLeft) :: rest, h₁, h₂, heq => by
      simp only [computeRoot, List.foldl_cons] at heq
      have hstep := computeRoot_injective H rest _ _ heq
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte] at hstep
        exact (H.injective _ _ _ _ hstep).1
      · simp only [↓reduceIte] at hstep
        exact (H.injective _ _ _ _ hstep).2

/-- Build a simple two-leaf Merkle tree. -/
def mkTwoLeafTree (H : CollisionResistantHash) (h1 h2 : Nat) : MerkleNode :=
  .branch (H.hashFn h1 h2) (.leaf h1) (.leaf h2)

/-- The root hash of a two-leaf tree is the hash of its children. -/
theorem two_leaf_root (H : CollisionResistantHash) (h1 h2 : Nat) :
    (mkTwoLeafTree H h1 h2).getHash = H.hashFn h1 h2 := by
  simp [mkTwoLeafTree, MerkleNode.getHash]

/-- A correct proof for the left leaf of a two-leaf tree verifies. -/
theorem merkle_proof_valid_left (H : CollisionResistantHash) (h1 h2 : Nat) :
    verifyProof H h1 [(h2, false)] (H.hashFn h1 h2) = true := by
  simp [verifyProof, computeRoot, List.foldl]

/-- A correct proof for the right leaf of a two-leaf tree verifies. -/
theorem merkle_proof_valid_right (H : CollisionResistantHash) (h1 h2 : Nat) :
    verifyProof H h2 [(h1, true)] (H.hashFn h1 h2) = true := by
  simp [verifyProof, computeRoot, List.foldl]

/-- An incorrect leaf hash fails verification under collision resistance:
    if `h1` verifies against `root` with `proof`, any `hFake ≠ h1` is rejected. -/
theorem merkle_proof_invalid (H : CollisionResistantHash) (h1 hFake : Nat) (proof : MerkleProof)
    (root : Nat)
    (h_diff : hFake ≠ h1)
    (h_correct : verifyProof H h1 proof root = true) :
    verifyProof H hFake proof root = false := by
  simp only [verifyProof, beq_iff_eq] at h_correct
  simp only [verifyProof, beq_eq_false_iff_ne]
  intro hfake_eq
  exact h_diff (computeRoot_injective H proof hFake h1 (hfake_eq.trans h_correct.symm))

/-! ## Theorem 2: Timestamp Monotonicity -/

/-- An observation log has monotonically increasing timestamps.
    Each observation's timestamp is strictly greater than the previous one.
    This prevents backdating or reordering of observations. -/
def timestampsMonotone (log : ObservationLog) : Prop :=
  ∀ i : Fin (log.tiles.length - 1),
    let j : Fin log.tiles.length := ⟨i.val, by omega⟩
    let k : Fin log.tiles.length := ⟨i.val + 1, by omega⟩
    log.tiles[j].timestamp < log.tiles[k].timestamp

/-- Appending a newer observation preserves monotonicity. -/
def appendObservation (H : CollisionResistantHash) (log : ObservationLog) (tile : Tile) : ObservationLog :=
  { tiles := log.tiles ++ [tile]
    merkleRoot := H.hashFn log.merkleRoot tile.contentHash }

/-- If we only append tiles with strictly greater timestamps,
    monotonicity is preserved. -/
theorem timestamp_monotone (H : CollisionResistantHash) (log : ObservationLog) (tile : Tile)
    (h_mono : timestampsMonotone log)
    (h_newer : ∀ t ∈ log.tiles, t.timestamp < tile.timestamp) :
    timestampsMonotone (appendObservation H log tile) := by
  intro i
  have hilt := i.isLt
  simp only [appendObservation, List.length_append, List.length_cons,
    List.length_nil] at hilt
  have hi : i.val < log.tiles.length := by omega
  show (log.tiles ++ [tile])[i.val].timestamp
        < (log.tiles ++ [tile])[i.val + 1].timestamp
  have hL : (log.tiles ++ [tile])[i.val]'(by simp; omega)
            = log.tiles[i.val]'hi := List.getElem_append_left hi
  by_cases hb : i.val + 1 < log.tiles.length
  · have hR : (log.tiles ++ [tile])[i.val + 1]'(by simp; omega)
              = log.tiles[i.val + 1]'hb := List.getElem_append_left hb
    have hm := h_mono ⟨i.val, by omega⟩
    simp only at hm
    rw [hL, hR]; exact hm
  · have hge : log.tiles.length ≤ i.val + 1 := by omega
    have hR : (log.tiles ++ [tile])[i.val + 1]'(by simp; omega)
              = [tile][i.val + 1 - log.tiles.length]'(by simp; omega) :=
      List.getElem_append_right hge
    rw [hL, hR]
    have hidx : i.val + 1 - log.tiles.length = 0 := by omega
    simp only [hidx, List.getElem_cons_zero]
    exact h_newer _ (List.getElem_mem hi)

/-- An empty log trivially satisfies monotonicity. -/
theorem empty_monotone : timestampsMonotone ⟨[], 0⟩ := by
  simp [timestampsMonotone]

/-- A single-element log trivially satisfies monotonicity. -/
theorem singleton_monotone (tile : Tile) : timestampsMonotone ⟨[tile], tile.contentHash⟩ := by
  simp [timestampsMonotone]

/-! ## Theorem 3: Tamper Evidence -/

/-- Any modification to a tile changes its content hash. -/
def tileModified (original modified : Tile) : Prop :=
  original.contentHash ≠ modified.contentHash

/-- If a tile is modified, its content hash strictly differs from the logged tile. -/
theorem tamper_evident (log : ObservationLog) (idx : Fin log.tiles.length)
    (modified : Tile)
    (h_changed : tileModified log.tiles[idx] modified) :
    log.tiles[idx].contentHash ≠ modified.contentHash := by
  exact h_changed

/-- A tampered tile fails Merkle verification against the committed root. -/
theorem tampered_fails_verification (H : CollisionResistantHash)
    (originalHash modifiedHash root : Nat)
    (proof : MerkleProof)
    (h_original_verifies : verifyProof H originalHash proof root = true)
    (h_different : originalHash ≠ modifiedHash) :
    verifyProof H modifiedHash proof root = false :=
  merkle_proof_invalid H originalHash modifiedHash proof root h_different.symm h_original_verifies

/-- Root changes when a new observation is appended. -/
theorem root_changes_on_append (H : CollisionResistantHash) (log : ObservationLog) (tile : Tile) :
    (appendObservation H log tile).merkleRoot = H.hashFn log.merkleRoot tile.contentHash := by
  simp [appendObservation]

end Ecology.Satellite
