import SectionConjecture.LogBound.AbelianPanel.Paths
import OAI.NumberTheory.Transcendence.MixedTate.AV.Analytic
import OAI.NumberTheory.Transcendence.MixedTate.AV.XPeriods

/-!
# Relative periods on the line between two marked group points
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Cell SFT AGp Geo Module

namespace SectionConjecture.LogBound.AbelianPanel.TwoMarks

variable {k : Type} [Field k] {T : AGp (Sp k)} (σ : k →+* ℂ)
    (x : Option Unit → (SFT.base (Sp k) ⟶ T.alg))

/-- The two marked endpoints viewed as group elements. -/
def endpoint (j : Option Unit) : T.pt (Sp.pt σ) :=
  (T.rawEquiv (Sp.pt σ)).symm ((markMap x).an (Sp.pt σ) (markPt (Sp.pt σ) (Option Unit) j))

lemma endpoint_apply (j : Option Unit) :
    endpoint σ x j = (T.rawEquiv (Sp.pt σ)).symm ((x j).pt (basePt (Sp.pt σ))) :=
  congrArg (T.rawEquiv (Sp.pt σ)).symm (markMap_pt (Sp.pt σ) x j)

variable [ExpTheory] (v : T.Lie (Sp.pt σ))
    (e : T.exp (Sp.pt σ) v = endpoint σ x (some ()) - endpoint σ x none)

/-- Project the line in the Lie algebra with displacement `v` to the group. -/
def lineRoute : Route x (Sp.pt σ) := AGp.straight _ _ v e

attribute [local irreducible] DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar Geo.dRforms Geo.toForm

variable [Geo.Comparison]

/-- Integrating the relative class along a straight lift evaluates its linear
functional on the displacement, oriented from the first to the second mark. -/
theorem read_line (hT : T.Good) {w : T.alg.AlgForms.E 1}
    (hw : T.alg.AlgForms.Cycle w) {L : Dual ℂ (T.Lie (Sp.pt σ))}
    (hl : LineEval (G := T) (Geo.asForm σ w) L) :
    read x (Sp.pt σ) ℂ (lineRoute σ x v e)
      (pullB (Sp.pt σ) ℂ 1 (toMarks x)
        ((T.alg.markCell x).period σ 1 (pairForm (markMap x) 1 w 0))) = L v := by
  have := hT.smooth
  have ha := pairFormCycle_one (markMap x) hw
  have rel := ha.pull_asForm σ
  have eq := relRestrictSmooth_period_pairForm σ ha
  rw [read_pull]
  refine (Betti.relValue_of_integral (asForm_closed σ hw) rel eq (lineRoute σ x v e)
    (F := algLine (endpoint σ x none) v) (fun _ _ => smooth_algLine ..)
    (fun _ => rfl)).trans ?_
  simp only [map_zero, Analytic.Form.value_zero, add_zero, sub_zero]
  exact hl.interval (endpoint σ x none) v

/-- For an invariant form the displacement is read by the extended Lie dual. -/
theorem read_invariant [CharZero k] (hT : T.Good) (ℓ : Dual k T.ratLie) :
    read x (Sp.pt σ) ℂ (lineRoute σ x v e)
      (pullB (Sp.pt σ) ℂ 1 (toMarks x)
        ((T.alg.markCell x).period σ 1 (pairForm (markMap x) 1 (T.invariantForm ℓ) 0))) =
      extendDual (Sp.pt σ) ℓ v :=
  read_line σ x v e hT (T.cycle_invariantForm ℓ)
    (lineEval_invariantForm ℓ (imageForm_asForm σ _))

end SectionConjecture.LogBound.AbelianPanel.TwoMarks
