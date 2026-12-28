import SectionConjecture.LogBound.SeedEstimates.ArchSlice
import SectionConjecture.LogBound.MovingGates.Vertical.Halo
import SectionConjecture.LogBound.MovingGates.Vertical.Analytic

/-!
# The vertical circle after all passive substitutions

Trmark 177–182, trcal 289–312. The cusp root is kept by the
substitution. Read the common base and the line increment from the
original formal markings at the actual arguments of a moving wire.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open DiagramBounds FourierGates MarkedCharts VolumeComparison Puiseux
open MovingGates MovingGates.Vertical
open scoped OAI.AlgebraicGeometry.ZilberPink.Grid

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} (wet : w.Wet)

/-- Evaluate a vertex of the original wire, keeping all passive arguments. -/
def lift (x θ : Circle) := evalMarkings σ (w.palette (pair x θ)) (wet _)

/-- Read the base at the first vertex and vertical angle one. -/
def foot (x : Circle) : w.S.A →+* ℂ :=
  (lift wet x 1 0).comp (Jet.origin w.S.C w.M.F)

private theorem evaluate_fixed (x θ : Circle) {f : Puiseux w.U.Var qbar}
    (hf : ∀ i ∈ f.support, i none = 0) :
    eval σ (w.palette (pair x θ)) (w.s.run f) =
      eval σ (w.palette (pair x 1)) (w.s.run f) := by
  apply tsum_congr
  intro i
  by_cases hi : i ∈ (w.s.run f).support
  · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (HahnSeries.SummableFamily.support_hsum_subset hi)
    have hz : i (w.axis false) = 0 := by
      rw [w.cusp, ← (w.s.mem_box ha).1 none w.fits.kept]
      exact hf a (w.s.support_term ha).1
    apply congrArg ((σ ((w.s.run f).coeff i)) * ·)
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j = w.axis false
    · simp [hj, hz]
    · simp only [palette, Puiseux.tint, Function.update_of_ne hj]
      rfl
  · rw [HahnSeries.mem_support, not_not] at hi
    simp only [term, hi, map_zero, zero_mul]

/-- Every vertex at every vertical angle lies above the original base. -/
theorem lift_base (x θ : Circle) (j : Fin (w.r.n + 1)) :
    (lift wet x θ j).comp (Jet.origin w.S.C w.M.F) = foot wet x := by
  apply RingHom.ext
  intro f
  let y := algebraMap w.S.C.B w.M.F.A (algebraMap w.S.A w.S.C.B f)
  change eval σ _ (w.s.run ((w.γ j).1 y)) = eval σ _ (w.s.run ((w.γ 0).1 y))
  unfold y
  rw [(w.γ j).2.base, (w.γ 0).2.base]
  exact evaluate_fixed x θ fun i hi => (baseSeries_support w.U w.M.q f i hi).2

/-- The output of an interior sheet supported away from the cusp exponent
is fixed even after the other variables are substituted. -/
theorem lift_interior (x θ : Circle) (j : Fin (w.r.n + 1))
    (h : ∀ f, ∀ i ∈ ((w.γ j).1 f).support, i none = 0) :
    lift wet x θ j = lift wet x 1 j :=
  RingHom.ext fun f => evaluate_fixed x θ (h f)

private theorem first_mark (h : w.r.centre 0 = w.S.c) (h' : w.r.arc 0 = Polynomial.X) :
    w.marks 0 (Jet.coord w.S.C w.M.F) =
      w.marks 0 (Jet.origin w.S.C w.M.F w.S.c) +
        HahnSeries.single (pin w.e (w.axis false) 1) 1 := by
  change w.s.run ((w.γ 0).1 (algebraMap w.S.C.B w.M.F.A w.S.C.w)) =
    w.s.run ((w.γ 0).1 (algebraMap w.S.C.B w.M.F.A
      (algebraMap w.S.A w.S.C.B w.S.c))) + _
  rw [(w.γ 0).2.line, (w.γ 0).2.base, vertexLine, h, h', Polynomial.eval₂_X, zRoot_pow_eq,
    pinJ_none_eq, w.s.run_add, w.s.run_single_kept, w.fits.rename_pin, w.cusp]
  intro j hj
  have ne : j ≠ none := fun e => w.fits.kept (e ▸ hj)
  simp [pin, ne]

/-- At the moving endpoint the increment is the prescribed cusp radius
divided by the powered inverse angle. -/
theorem lift_rim (h : w.r.centre 0 = w.S.c) (h' : w.r.arc 0 = Polynomial.X)
    (x θ : Circle) :
    fibreLit w.M (foot wet x) (foot wet x w.S.c)
      ((Real.exp (-ℓ.S false) : ℂ) / ((rootHalo (ℓ.e false)).turn θ : ℂ)) (lift wet x θ 0) := by
  refine ⟨lift_base wet x θ 0, ?_⟩
  have he := RingHom.congr_fun (lift_base wet x θ 0) w.S.c
  rw [← he, RingHom.comp_apply]
  unfold lift
  rw [evalMarkings_apply, evalMarkings_apply, first_mark h h',
    eval_add (wet _ 0 _) (absolute_single _ fun j _ => pin_nonneg _ _ _ j),
    eval_single, map_one, one_mul, ← vertical_pow]
  congr 1
  rw [mon, Finset.prod_eq_single (w.axis false)]
  · rw [pin, Pi.single_eq_same, Nat.cast_one, mul_one, zpow_natCast, w.active, w.orders]
    rfl
  · intro j _ hj
    simp [pin, hj]
  · simp

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
