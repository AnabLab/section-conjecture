import SectionConjecture.LogBound.SeedEstimates.WireFrames
import SectionConjecture.LogBound.TraceCharts.TaylorPoint
import SectionConjecture.LogBound.LocalSplitting.TwoCentres
import SectionConjecture.LogBound.Specialize.Run

/-!
# The issued ray to an ordinary auxiliary stop

Trmark 164–220, trcal 193–258. At each ordinary auxiliary stop the
issued marking can be evaluated along the whole ray to the origin,
including the passive arguments. Its value at zero uses the original
formal marking. All such paths lie above the same base motion.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open SurfaceMetric Matrix HodgeState MarkedSystems
open Arith TraceCharts LocalSplitting Specialize
open scoped Grid Alphabet UpperHalfPlane

variable {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {b : TensorBand} {w : Wire b ℓ σ} {k : Fin (w.r.n + 1)}

/-- The possible poles in a priced marking are in the cusp variable
alone. At a zero arc even that variable is absent. -/
private theorem tip_nonneg (zero : w.r.arc k = 0) (f : w.M.F.A) :
    ∀ i ∈ (w.marks k f).support, 0 ≤ i := by
  apply run_support_nonneg w.s
  have hv : IsVertex w.M w.U (w.r.centre k) 0 (w.γ k).1 := by
    simpa only [zero] using (w.γ k).2
  obtain ⟨t, ht, hb⟩ := (w.lit k).2
  obtain ⟨p, o, hpo⟩ := hb f
  obtain ⟨v⟩ := (inferInstance : Nonempty (Emb qbar))
  have H := pole_iff.mp (hpo v 0).quote.pole () ()
  have hc : PowerSeries.coeff 0 (t f) = (w.γ k).1 f := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ht.center]
  intro i hi j
  by_cases h : j = none
  · subst j
    exact (IsVertex.zero_arc_support hv f i hi).ge
  have := H i (by simpa [Puiseux.box, hc] using hi) j
  simpa [pin, Pi.single_apply, h] using this

variable (wet : w.Wet) (x : Circle)

private theorem norm_le (z : unitInterval) : ‖((z : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg z.2.1]
  exact z.2.2

private theorem mark_origin (k : Fin (w.r.n + 1)) (f : w.S.A) :
    w.marks k (Jet.origin w.S.C w.M.F f) =
      w.s.run (w.U.baseSeries w.M.q f) :=
  congrArg w.s.run ((w.γ k).2.base f)

private theorem base_nonneg (f : w.S.A) :
    ∀ i ∈ (w.marks 0 (Jet.origin w.S.C w.M.F f)).support, 0 ≤ i := by
  rw [mark_origin]
  exact run_support_nonneg w.s (baseSeries_nonneg w.U w.M.q f)

/-- The motion on the base, reading the same variables as the issued wire. -/
def baseRay (z : unitInterval) : w.S.A →+* ℂ :=
  let u := ((z : ℝ) : ℂ) • w.palette (pair x 1)
  let a := (w.marks 0).comp (Jet.origin w.S.C w.M.F)
  (evalRingHom σ u).comp (a.codRestrict (absoluteRing σ u) (fun f =>
    TaylorPoint.absolute_smul σ (base_nonneg f) (wet _ 0 _) (norm_le z)))

theorem baseRay_zero : baseRay wet x 0 = σ.comp w.M.q := by
  refine RingHom.ext fun f => ?_
  change eval σ (((0 : ℝ) : ℂ) • w.palette (pair x 1))
    (w.marks 0 (Jet.origin w.S.C w.M.F f)) = σ (w.M.q f)
  rw [Complex.ofReal_zero, zero_smul, TaylorPoint.eval_zero_point, mark_origin,
    coeff_run_zero, baseSeries_coeff_zero]

theorem baseRay_one : baseRay wet x 1 = foot wet x := by
  refine RingHom.ext fun f => ?_
  change eval σ (((1 : ℝ) : ℂ) • w.palette (pair x 1))
    (w.marks 0 (Jet.origin w.S.C w.M.F f)) = eval σ (w.palette (pair x 1))
      (w.marks 0 (Jet.origin w.S.C w.M.F f))
  rw [Complex.ofReal_one, one_smul]

theorem baseRay_continuous (f : w.S.A) : Continuous (fun z => baseRay wet x z f) :=
  (TaylorPoint.continuousOn_eval_smul σ (base_nonneg f) (wet (pair x 1) 0 _)).comp_continuous
    (Complex.continuous_ofReal.comp continuous_subtype_val)
    (fun z => by simpa using norm_le z)

/-- The substituted coordinates on this motion, including its start
where the arguments vanish. -/
theorem baseRay_coord (z : unitInterval) (j : Fin (w.U.g + 1)) :
    baseRay wet x z (w.U.u j) = σ (w.M.q (w.U.u j)) +
      subPt w.s σ (((z : ℝ) : ℂ) • w.palette (pair x 1)) (some j) := by
  let v := ((z : ℝ) : ℂ) • w.palette (pair x 1)
  have ha : Absolute σ v (w.marks 0 (Jet.origin w.S.C w.M.F (w.U.u j))) :=
    TaylorPoint.absolute_smul σ (base_nonneg _) (wet _ 0 _) (norm_le z)
  change eval σ v (w.marks 0 (Jet.origin w.S.C w.M.F (w.U.u j))) = _ + subPt w.s σ v _
  rw [mark_origin, baseSeries_u, Subst.run_add, Subst.run_C] at ha ⊢
  have hx := ha.add (absolute_C (w.M.q (w.U.u j))).neg
  rw [add_right_comm, add_neg_cancel, zero_add] at hx
  rw [eval_add (absolute_C _) hx, eval_C]
  congr 1
  by_cases h : some j ∈ w.s.moved
  · rw [w.s.run_single_moved h, subPt, ite_eq_left h]
  rw [subPt, ite_eq_right h, w.s.run_single_kept
    (fun i hi => Pi.single_eq_of_ne (fun (e : i = some j) => h (e ▸ hi)) _)]
  have ren : w.s.rename (Pi.single (some j) 1) = Pi.single (w.s.ι (some j)) 1 := by
    funext y
    by_cases hy : y = w.s.ι (some j)
    · subst y
      rw [w.s.rename_ι h, Pi.single_eq_same, Pi.single_eq_same]
    rw [Pi.single_eq_of_ne hy, Subst.rename_apply]
    refine Finset.sum_eq_zero fun i hi => Pi.single_eq_of_ne (fun (e : i = some j) => hy ?_) _
    exact e ▸ (Finset.mem_filter.mp hi).2.symm
  rw [ren, eval_single, map_one, one_mul, mon, Fintype.prod_eq_single (w.s.ι (some j))]
  · simp
  · intro i hi
    simp [hi]

/-- The issued auxiliary lift from the constant coefficient of the
actual marking to the original position at vertical angle one. -/
theorem auxiliary_ray (zero : w.r.arc k = 0) :
    ∃ q : unitInterval → w.M.F.A →+* ℂ,
      (∀ f, Continuous (fun z => q z f)) ∧
      (∀ z, (q z).comp (Jet.origin w.S.C w.M.F) = baseRay wet x z) ∧
      (∀ z, q z (Jet.coord w.S.C w.M.F) = baseRay wet x z (w.r.centre k)) ∧
      (∀ f, q 0 f = σ (((w.γ k).1 f).coeff 0)) ∧
      q 1 = lift wet x 1 k := by
  let v (z : unitInterval) := ((z : ℝ) : ℂ) • w.palette (pair x 1)
  let q (z : unitInterval) : w.M.F.A →+* ℂ :=
    (evalRingHom σ (v z)).comp ((w.marks k).codRestrict (absoluteRing σ (v z))
      (fun f => TaylorPoint.absolute_smul σ (tip_nonneg zero f) (wet _ k f) (norm_le z)))
  have hb (z : unitInterval) : (q z).comp (Jet.origin w.S.C w.M.F) = baseRay wet x z := by
    refine RingHom.ext fun f => ?_
    change eval σ (v z) (w.marks k (Jet.origin w.S.C w.M.F f)) =
      eval σ (v z) (w.marks 0 (Jet.origin w.S.C w.M.F f))
    rw [mark_origin, mark_origin]
  refine ⟨q, fun f => ?_, hb, fun z => ?_, fun f => ?_, RingHom.ext fun f => ?_⟩
  · exact (TaylorPoint.continuousOn_eval_smul σ (tip_nonneg zero f)
      (wet (pair x 1) k f)).comp_continuous
      (Complex.continuous_ofReal.comp continuous_subtype_val)
      (fun z => by simpa using norm_le z)
  · rw [← hb]
    change eval σ (v z) (w.s.run ((w.γ k).1 (algebraMap w.S.C.B w.M.F.A w.S.C.w))) =
      eval σ (v z) (w.marks k (Jet.origin w.S.C w.M.F _))
    rw [mark_origin, (w.γ k).2.line, vertexLine, zero, Polynomial.eval₂_zero, add_zero]
  · change eval σ (v 0) (w.s.run ((w.γ k).1 f)) = _
    rw [show v 0 = 0 by simp [v], TaylorPoint.eval_zero_point, coeff_run_zero]
  · change eval σ (v 1) (w.marks k f) = eval σ (w.palette (pair x 1)) (w.marks k f)
    rw [show v 1 = w.palette (pair x 1) by simp [v]]

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
