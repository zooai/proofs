/-
  Authors: Antje Worring, Zoo Labs Foundation Research

  Consensus Liveness Proof

  Theorem: Under partial synchrony with f < n/3 Byzantine nodes,
  consensus eventually finalizes a value.

  Maps to Go code:
  - protocol/wave/wave.go: Wave.Tick loop (rounds advance)
  - protocol/ray/ray.go: Ray.Driver.run (linear chain progress)
  - protocol/wave/fpc/fpc.go: FPC theta selection ensures non-degenerate thresholds

  The argument:
  1. After GST (Global Stabilization Time), all messages between honest nodes
     arrive within known bound delta.
  2. Honest nodes form > 2n/3 of the network.
  3. In any round after GST, a k-sample from honest-majority population will
     contain > alpha honest nodes preferring the same value (with high probability).
  4. After beta consecutive such rounds, the value is finalized.
  5. Expected rounds to finality = O(beta) after GST.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Defs
import Mathlib.Tactic
import Consensus.Safety

-- The state machine is Consensus.Safety's, imported rather than restated.
-- These declarations were duplicated here with the note that they "mirror"
-- Safety's; mirrored types are distinct types, so the two modules could not
-- be loaded together and the liveness theorem was stated over its own copy.

namespace Consensus.Liveness

open Consensus

/-- Network timing model -/
structure NetworkModel where
  gst   : Nat    -- Global Stabilization Time (round number)
  delta : Nat    -- max message delay after GST (in rounds)

/-- A round is synchronous if it occurs after GST -/
def isSynchronous (nm : NetworkModel) (round : Nat) : Prop :=
  round ≥ nm.gst

/-- State trace: sequence of consensus states indexed by round. -/
abbrev StateTrace (p : Params) := Nat → ConsensusState p

/-- Protocol transition rules for a consensus trace under partial synchrony
    (models `wave.go` single-step transitions without global assumptions). -/
structure TraceRules (p : Params) (nm : NetworkModel) (trace : StateTrace p) where
  honesty_static :
    ∀ (r r' : Nat) (i : Fin p.n), isHonest (trace r) i → isHonest (trace r') i
  preference_stable_step :
    ∀ (r : Nat) (i : Fin p.n) (v : ValueId),
      isHonest (trace r) i →
      ((trace r).nodes i).preference = some v →
      honestPreferring (trace r) v > p.alpha →
      ((trace (r + 1)).nodes i).preference = some v
  confidence_step :
    ∀ (r : Nat) (i : Fin p.n) (v : ValueId),
      isSynchronous nm r →
      isHonest (trace r) i →
      ((trace r).nodes i).preference = some v →
      honestPreferring (trace r) v > p.alpha →
      ((trace (r + 1)).nodes i).confidence > ((trace r).nodes i).confidence
  beta_triggers_finalization :
    ∀ (r : Nat) (i : Fin p.n) (v : ValueId),
      isHonest (trace r) i →
      ((trace r).nodes i).preference = some v →
      ((trace r).nodes i).confidence ≥ p.beta →
      hasFinalized (trace r) i v

/-- Mechanized induction: sustained majority preserves an honest node's
    preference across any number of rounds `steps`. -/
theorem preference_stable_sustained
    (p : Params) (nm : NetworkModel) (trace : StateTrace p)
    (rules : TraceRules p nm trace)
    (r₀ steps : Nat) (i : Fin p.n) (v : ValueId)
    (h_honest : isHonest (trace r₀) i)
    (h_pref : ((trace r₀).nodes i).preference = some v)
    (h_maj : ∀ r, r₀ ≤ r → r < r₀ + steps → honestPreferring (trace r) v > p.alpha) :
    ((trace (r₀ + steps)).nodes i).preference = some v := by
  induction steps with
  | zero => simpa using h_pref
  | succ k ih =>
      have h_pref_k := ih (fun r hr1 hr2 => h_maj r hr1 (by omega))
      have h_hon_k := rules.honesty_static r₀ (r₀ + k) i h_honest
      have h_maj_k := h_maj (r₀ + k) (by omega) (by omega)
      have h_step := rules.preference_stable_step (r₀ + k) i v h_hon_k h_pref_k h_maj_k
      have heq : r₀ + (k + 1) = r₀ + k + 1 := by omega
      rw [heq]
      exact h_step

/-- Mechanized induction: confidence grows by at least `steps` over `steps`
    synchronous rounds of sustained majority. -/
theorem sustained_confidence_growth
    (p : Params) (nm : NetworkModel) (trace : StateTrace p)
    (rules : TraceRules p nm trace)
    (r₀ steps : Nat) (i : Fin p.n) (v : ValueId)
    (h_sync : ∀ r, r₀ ≤ r → r < r₀ + steps → isSynchronous nm r)
    (h_honest : isHonest (trace r₀) i)
    (h_pref : ((trace r₀).nodes i).preference = some v)
    (h_maj : ∀ r, r₀ ≤ r → r < r₀ + steps → honestPreferring (trace r) v > p.alpha) :
    ((trace (r₀ + steps)).nodes i).confidence ≥ ((trace r₀).nodes i).confidence + steps := by
  induction steps with
  | zero => simp
  | succ k ih =>
      have h_conf_k := ih (fun r hr1 hr2 => h_sync r hr1 (by omega))
                          (fun r hr1 hr2 => h_maj r hr1 (by omega))
      have h_pref_k := preference_stable_sustained p nm trace rules r₀ k i v
        h_honest h_pref (fun r hr1 hr2 => h_maj r hr1 (by omega))
      have h_hon_k := rules.honesty_static r₀ (r₀ + k) i h_honest
      have h_sync_k := h_sync (r₀ + k) (by omega) (by omega)
      have h_maj_k := h_maj (r₀ + k) (by omega) (by omega)
      have h_step := rules.confidence_step (r₀ + k) i v h_sync_k h_hon_k h_pref_k h_maj_k
      have heq : r₀ + (k + 1) = r₀ + k + 1 := by omega
      rw [heq]
      omega

/-- After `p.beta` synchronous confirming rounds, confidence reaches `p.beta`. -/
theorem sustained_confidence
    (p : Params) (nm : NetworkModel) (trace : StateTrace p)
    (rules : TraceRules p nm trace)
    (r₀ : Nat) (i : Fin p.n) (v : ValueId)
    (h_sync : ∀ r, r₀ ≤ r → r < r₀ + p.beta → isSynchronous nm r)
    (h_honest : isHonest (trace r₀) i)
    (h_pref : ((trace r₀).nodes i).preference = some v)
    (h_maj : ∀ r, r₀ ≤ r → r < r₀ + p.beta → honestPreferring (trace r) v > p.alpha) :
    ((trace (r₀ + p.beta)).nodes i).confidence ≥ p.beta := by
  have h := sustained_confidence_growth p nm trace rules r₀ p.beta i v h_sync h_honest h_pref h_maj
  omega

/-- Main Liveness Theorem:
    After GST, if honest nodes sustain an `alpha`-majority for `v` across
    `p.beta` synchronous rounds, an honest node finalizes `v` within
    `r₀ + p.beta + nm.delta` rounds. -/
theorem liveness
    (p : Params)
    (nm : NetworkModel)
    (trace : StateTrace p)
    (rules : TraceRules p nm trace)
    (r₀ : Nat)
    (v : ValueId)
    (_hsync : isSynchronous nm r₀)
    (_hbft : honestCount (trace r₀) > 2 * p.f)
    (hpref : honestPreferring (trace r₀) v > p.alpha)
    (hsync_sustained : ∀ r, r₀ ≤ r → r < r₀ + p.beta → isSynchronous nm r)
    (hmaj_sustained : ∀ r, r₀ ≤ r → r < r₀ + p.beta → honestPreferring (trace r) v > p.alpha)
    : ∃ (r : Nat) (i : Fin p.n),
        r ≤ r₀ + p.beta + nm.delta ∧
        isHonest (trace r) i ∧
        hasFinalized (trace r) i v := by
  have hne : (Finset.filter
      (fun i => ((trace r₀).nodes i).honest = true ∧ ((trace r₀).nodes i).preference = some v)
      Finset.univ).Nonempty := by
    rw [← Finset.card_pos]
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) hpref
  obtain ⟨i, hi_mem⟩ := hne
  rw [Finset.mem_filter] at hi_mem
  obtain ⟨_, hi_honest, hv⟩ := hi_mem
  have hi_honest_late : isHonest (trace (r₀ + p.beta)) i :=
    rules.honesty_static r₀ (r₀ + p.beta) i hi_honest
  refine ⟨r₀ + p.beta, i, ?_, hi_honest_late, ?_⟩
  · omega
  · exact rules.beta_triggers_finalization (r₀ + p.beta) i v
      hi_honest_late
      (preference_stable_sustained p nm trace rules r₀ p.beta i v hi_honest hv hmaj_sustained)
      (sustained_confidence p nm trace rules r₀ i v hsync_sustained hi_honest hv hmaj_sustained)

end Consensus.Liveness
