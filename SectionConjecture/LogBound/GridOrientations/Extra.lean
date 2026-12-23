import SectionConjecture.LogBound.GridOrientations.Unscaled
import SectionConjecture.LogBound.GridOrientations.Defect
import SectionConjecture.LogBound.GridOrientations.Shears

/-!
# Representatives and full-band estimates

[A, §E.8]. Combine the metric, symmetry and averaging
lemmas at the level of the actual representatives.
-/

namespace SectionConjecture.LogBound.GridOrientations

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Schanuel.MovingFlags
open FullBand
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds

variable [Digit] {α : Type} {B : Batch α} [B.VanishingBatch] {t : Therm}

/-- A representative can be changed off a large set, keeping it
over the same band. The predicate can depend on the index. -/
theorem patch {I : Type} [Finite I] {x : BandFamily B t I} {a : FullBand B t I}
    (hx : x.Shows a) (p : ∀ i, StateSpace (B.arena i) t I → Prop)
    (all : ∀ i, ∃ z, p i z) (ok : ∀ᶠ i in B.U, p i (x i)) :
    ∃ y : BandFamily B t I, y.Shows a ∧ (∀ᶠ i in B.U, y i = x i) ∧ ∀ i, p i (y i) := by
  classical
  choose w hw using all
  let y : BandFamily B t I := fun i => if p i (x i) then x i else w i
  have he : ∀ᶠ i in B.U, y i = x i := ok.mono fun i hi => by simp [y, hi]
  refine ⟨y, hx.of_eventuallyEq (he.mono fun _ e => e.symm), he, fun i => ?_⟩
  dsimp [y]
  split
  · assumption
  · exact hw i

/-- Localization and the Maxwell identities can always be
satisfied, by applying the prefix projections to a single step. -/
theorem populate (A : Arena) [A.FlagInterpolation] [A.Fold] (t : Therm)
    (I : Type) [Finite I] :
    (∃ x : StateSpace A t I, x.Localized ∧ x.RMaxwell) ∧
    (∃ x : ComplexState A t I, x.Localized ∧ x.Maxwell) := by
  have p := StateSpace.heats_step (A := A) (t := t) (ι := I) 0
  have q := StateSpace.heats_step (A := A) (t := t) (ι := I × Bool) 0
  exact ⟨⟨_, StateSpace.localized_realMaxwell p, StateSpace.realMaxwell_isMaxwell _⟩,
    ⟨_, StateSpace.localized_complexMaxwell q, StateSpace.complexMaxwell_isMaxwell _⟩⟩

/-- The macroscopic statements of FullBand/Restrictions.lean.
The family, metric and shear assertions all use the same core. -/
theorem extra (B : Batch α) [B.VanishingBatch] (t : Therm)
    (I : Type) [Fintype I] [DecidableEq I] : FullBand.Extra B t I where
  modular_lattice := inferInstance
  shows := FullBand.shows
  change hx h := hx.of_eventuallyEq (h.mono fun _ e => e.symm)
  populate i := populate (B.arena i) t I
  patch := patch
  say_default := fullIn_default
  full_order := fullIn_le_fullIn
  restrict_order := restrict_mono
  deeper_shows hx u := hx.deeper u
  radial_enough := B.deepIn_radial
  D7 := integral
  sq_bound := sq_le
  full_d := fullDistance
  D_nonnegative := D_nonneg
  smith_d h a b J := rooted_mono ⟨_, rfl⟩ ⟨_, rfl⟩ (smith_sq h a b J)
  same_length h a b := by rw [length_act h, length_act h, sub_sub_sub_cancel_right]
  lattice_symmetry h a b := ⟨act_le_act h, act_inf h a b, act_sup h a b⟩
  dial_shows hx s := hx.dial s
  dial_fixed m _ c h := m.dial_eq_self (B.eval_zero_of_bound c h)
  forget m := m.real
  normalized hx hy ha hb :=
    ⟨hx.normalizedLow hy ha hb, hx.normalizedHigh hy ha hb⟩
  shear := realShear
  complex_tensor hx hy := hx.ctensor hy
  shear_label := labelShear
  shear_wire := wireShear
  link hx hy r := ⟨CalibrationTest.good_link r hx.live hy.live, CalibrationTest.sample_link hx hy⟩

end
end SectionConjecture.LogBound.GridOrientations
