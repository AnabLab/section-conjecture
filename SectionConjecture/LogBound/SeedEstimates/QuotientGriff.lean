import SectionConjecture.LogBound.SeedEstimates.DetectorQuotient
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.InheritingTransversality

/-!
# Descending transversality to the fixed detector quotient

For #2721 and #3672, step 6c, trperiod 1129–1155. Slopes may be
realized on different principal refinements. Only the restriction of
the centre to the original detector enters its connection. Use the
same quotient and horizontal map for all slopes and all derivations.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped LaurentSeries

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
    {K : IntermediateField ℚ ℂ} {D : Desk K} {f : Pass D X.X.H}
    {w : DetectorData X Y} (Q : QuotientData w f)
    {H : Hall} {h : Pass H X.X.H} {ψ : H.A →+* K}

/-- Contracting the pulled detector form commutes with a change of desk
over the same generic centre. No common lift of the two desks is needed. -/
theorem QuotientData.horizontal_of_agree (centre : ψ.comp h.ψ = D.val.comp f.ψ) :
    Horizontal (((Y.c.panel.pull w.j).pull h).matrix ψ) Q.conn (Q.q.dR.map Q.E.val) := by
  have e : (((Y.c.panel.pull w.j).pull h).matrix ψ) =
      (((Y.c.panel.pull w.j).pull f).matrix D.val) := by
    funext δ
    rw [detector_matrix, detector_matrix]
    change ∑ i, δ ((ψ.comp h.ψ) (w.j.ψ (Y.B.face.X i))) •
        (Y.V.ω (some i)).map ((ψ.comp h.ψ).comp (w.j.ψ.comp Y.B.base.ψ)) = _
    rw [centre]
    rfl
  rw [e]
  exact Q.horizontal

/-- Apply this to each actual ray, with its own pass and parameter.
The right hand side uses only the original quotient. -/
theorem QuotientData.griff_of_agree (centre : ψ.comp h.ψ = D.val.comp f.ψ)
    {F : ModuleFlag K⸨X⸩ n} {δ : Option (Derivation ℚ K K)}
    (griff : F.Griff (covL (((Y.c.panel.pull w.j).pull h).matrix ψ) δ)) :
    (F.map (castL (Q.q.dR.map Q.E.val))).Griff (covL Q.conn δ) :=
  griff.map ((Q.horizontal_of_agree centre).covL_mulVec δ)

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
