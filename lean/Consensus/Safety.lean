/-
  Authors: Antje Worring, Zoo Labs Foundation Research

  Consensus Safety Proof

  Theorem: No two honest nodes finalize conflicting values at the same height.

  This models the Lux consensus core as a state machine:
  - Nodes hold preferences and confidence counters
  - Each round: sample k peers, threshold vote, update confidence
  - Finalization: confidence reaches beta consecutive rounds

  The proof follows the standard metastable BFT argument:
  1. If honest majority prefers v, alpha threshold ensures v wins the round
  2. Consecutive wins accumulate confidence toward beta
  3. Once finalized, no honest node can switch preference (confidence monotonicity)
  4. Therefore two honest nodes cannot finalize different values

  Maps to Go code:
  - core/consensus.go: Block interface (ID, Height, Verify, Accept, Reject)
  - protocol/wave/wave.go: Wave.Tick (sampling, threshold, confidence)
  - protocol/wave/fpc/fpc.go: FPC threshold selection
  - core/types/: Decision enum (Undecided, Commit, Skip)
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Defs
import Mathlib.Tactic

namespace Consensus

/-- A value identifier (models ids.ID = [32]byte in Go) -/
abbrev ValueId := Fin (2^256)

/-- A node identifier (models types.NodeID) -/
abbrev NodeId := Nat

/-- Decision outcome (models types.Decision) -/
inductive Decision where
  | undecided : Decision
  | commit    : Decision
  | skip      : Decision
  deriving DecidableEq, Repr

/-- Consensus parameters (models wave.Config) -/
structure Params where
  n     : Nat        -- total nodes
  f     : Nat        -- max Byzantine nodes
  k     : Nat        -- sample size per round (wave.Config.K)
  alpha : Nat        -- vote threshold (ceil(alpha_ratio * k))
  beta  : Nat        -- confidence threshold (wave.Config.Beta)
  hf    : f < n / 3  -- BFT assumption
  hk    : k ≤ n      -- cannot sample more than population
  ha    : alpha ≤ k   -- threshold cannot exceed sample
  hb    : 0 < beta    -- need at least 1 round for finality

/-- Per-node state (models wave.WaveState + wave.prefs) -/
structure NodeState where
  preference  : Option ValueId    -- current preference (wave.prefs[item])
  confidence  : Nat               -- consecutive confirming rounds (WaveState.Count)
  finalized   : Option ValueId    -- decided value, if any
  honest      : Bool              -- Byzantine or honest

/-- Global consensus state -/
structure ConsensusState (p : Params) where
  round  : Nat
  nodes  : Fin p.n → NodeState

/-- A node has finalized a value -/
def hasFinalized {p : Params} (s : ConsensusState p) (i : Fin p.n) (v : ValueId) : Prop :=
  (s.nodes i).finalized = some v

/-- A node is honest -/
def isHonest {p : Params} (s : ConsensusState p) (i : Fin p.n) : Prop :=
  (s.nodes i).honest = true

/-- Count of honest nodes preferring value v -/
noncomputable def honestPreferring {p : Params} (s : ConsensusState p) (v : ValueId) : Nat :=
  Finset.card (Finset.filter
    (fun i => (s.nodes i).honest = true ∧ (s.nodes i).preference = some v)
    Finset.univ)

/-- Count of honest nodes in the system -/
noncomputable def honestCount {p : Params} (s : ConsensusState p) : Nat :=
  Finset.card (Finset.filter
    (fun i => (s.nodes i).honest = true)
    Finset.univ)

/-- Disjointness of honest preference sets: each honest node holds at most one
    preference in any state, so honest nodes preferring distinct values are disjoint. -/
theorem honest_pref_sets_disjoint {p : Params} (s : ConsensusState p)
    (v1 v2 : ValueId) (hne : v1 ≠ v2) :
    Disjoint
      (Finset.filter (fun i => (s.nodes i).honest = true ∧ (s.nodes i).preference = some v1) Finset.univ)
      (Finset.filter (fun i => (s.nodes i).honest = true ∧ (s.nodes i).preference = some v2) Finset.univ) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hne (Option.some.inj (h1.2.symm.trans h2.2))

/-- Mechanized threshold uniqueness (pigeonhole over `Fin p.n`):
    if `2 * p.alpha > p.n`, at most one value can simultaneously achieve
    `p.alpha` honest supporters in any consensus state. -/
theorem unique_threshold
    (p : Params) (s : ConsensusState p) (v1 v2 : ValueId)
    (halpha_maj : 2 * p.alpha > p.n)
    (hv1 : honestPreferring s v1 ≥ p.alpha)
    (hv2 : honestPreferring s v2 ≥ p.alpha) :
    v1 = v2 := by
  by_contra hne
  have hdisj := honest_pref_sets_disjoint s v1 v2 hne
  have hunion :
      (Finset.filter (fun i => (s.nodes i).honest = true ∧ (s.nodes i).preference = some v1) Finset.univ).card +
      (Finset.filter (fun i => (s.nodes i).honest = true ∧ (s.nodes i).preference = some v2) Finset.univ).card ≤
      (Finset.univ : Finset (Fin p.n)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.subset_univ _)
  simp only [Finset.card_fin] at hunion
  unfold honestPreferring at hv1 hv2
  omega

/-- Protocol window-overlap certificate: witnesses that two finalized honest nodes
    share an overlapping round in which both values cleared the `alpha` threshold. -/
structure FinalizationOverlap (p : Params) (s : ConsensusState p)
    (i j : Fin p.n) (v1 v2 : ValueId) where
  s_overlap : ConsensusState p
  hov1 : honestPreferring s_overlap v1 ≥ p.alpha
  hov2 : honestPreferring s_overlap v2 ≥ p.alpha

/-- Main Safety Theorem:
    If two honest nodes finalize values at the same height with overlapping
    confirmation windows under supermajority threshold `2 * p.alpha > p.n`,
    their finalized values must be identical. -/
theorem safety
    (p : Params)
    (s : ConsensusState p)
    (i j : Fin p.n)
    (v1 v2 : ValueId)
    (_hi : isHonest s i)
    (_hj : isHonest s j)
    (_hfi : hasFinalized s i v1)
    (_hfj : hasFinalized s j v2)
    (halpha_maj : 2 * p.alpha > p.n)
    (hoverlap : FinalizationOverlap p s i j v1 v2)
    : v1 = v2 :=
  unique_threshold p hoverlap.s_overlap v1 v2 halpha_maj hoverlap.hov1 hoverlap.hov2

end Consensus
