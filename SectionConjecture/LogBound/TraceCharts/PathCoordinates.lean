import SectionConjecture.LogBound.TraceCharts.TaylorPoint

/-!
# Comparing a pair of lifts over the chart coordinates

Trmark 124–149. After fixing the sample, the remaining parameters
move the base through a connected set. The starting point may
already have a nonzero auxiliary coordinate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux MarkedCharts

variable {S : Bottom}

/-- Two lifts on the bottom chart agree along the whole displacement
if their coordinates agree and their starting points coincide. -/
theorem EtaleLift.eqOn_of_coords (U : Coords S) {Y : Type} [TopologicalSpace Y]
    {D : Set Y} {a b : Y → S.A →+* ℂ} (hD : IsPreconnected D)
    (ha : ∀ x, ContinuousOn (fun y => a y x) D)
    (hb : ∀ x, ContinuousOn (fun y => b y x) D)
    (hs : ∀ y ∈ D, ∀ i, a y (U.u i) = b y (U.u i))
    {y₀ : Y} (hy₀ : y₀ ∈ D) (h₀ : a y₀ = b y₀) : Set.EqOn a b D := by
  let _ := (MvPolynomial.aeval (R := ℚ) U.u).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial U.V ℚ) S.A := U.etale
  refine EtaleLift.eqOn_of_isPreconnected (P := MvPolynomial U.V ℚ) hD ha hb ?_ hy₀ h₀
  intro y hy p
  let π := algebraMap (MvPolynomial U.V ℚ) S.A
  have h : (a y).comp π = (b y).comp π := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · exact DFunLike.congr_fun (RingHom.ext_rat
        ((a y).comp (π.comp MvPolynomial.C)) ((b y).comp (π.comp MvPolynomial.C))) r
    · have hx : π (MvPolynomial.X i) = U.u i := MvPolynomial.aeval_X U.u i
      rw [RingHom.comp_apply, RingHom.comp_apply, hx, hs y hy i]
  exact DFunLike.congr_fun h p

end
end SectionConjecture.LogBound.TraceCharts
