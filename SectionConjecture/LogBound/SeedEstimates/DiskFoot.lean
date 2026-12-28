import SectionConjecture.LogBound.SeedEstimates.TablePoint
import SectionConjecture.LogBound.SeedEstimates.PassiveDisk

/-!
# The horizontal disk reads the foot of the issued wire

Trmark 155–174, 187–220. Evaluate on the same displacement and
the same horizontal sample as the first vertex. This is independent
of the choice of columns and of the vertical comparison.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport Availability
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open Transport.PeriodCalibration MarkedCharts HallFrames
open ArchSlice DiagramBounds FourierGates VolumeComparison Puiseux MovingGates Specialize
open scoped Grid Alphabet
open Transport.Transit PuiseuxBounds TraceCharts LocalSplitting RoomCap Polynomial Metric

variable {I : Type} [Fintype I] [DecidableEq I] {J : Hall}
    {O : VariationTuple} {A : TensorPresentation O I}
    {C : Cage J} {f : ∀ j, Pass C.W (O.U j)}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {π : T → J.Pt}
    {p : Placement C P (fun t => (π t).toRingHom)}
    {m det bound : ℕ} {G : NamedFrame A f p m det bound}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {K : Region}
    {w : Wire ⟨FI.of I, K⟩ ℓ σ}
variable {a : TablePoint G w} {R : Type} [CommRing R] [Algebra R[X] J.A]
    {ev : J.A →+* R} {χ : R →+* ℂ} {ι : Type} {b : ι → J.A}
    {Z : Set (ι → ℂ)} {δ : ℝ}

section Helpers

/-- A continuous family of points of the chart, over the coordinates
shifted along a path below the mixed point of the wire, is the evaluated
Taylor series at the end of the path once it is so at the start. -/
private theorem taylor_end (room : w.Room) (u : Spin) {d : unitInterval → w.U.Var → ℂ}
    (hd : Continuous d) (below : ∀ t i, ‖d t i‖ ≤ ‖subPt w.s σ (w.palette u) i‖)
    {π : unitInterval → w.S.A →+* ℂ} (cont : ∀ f, Continuous fun t => π t f)
    (start : ∀ f, π 0 f = eval σ (d 0) (TaylorPoint.chartSeries w.U w.M.q f))
    (coord : ∀ t i, π t (w.U.u i) = σ (w.M.q (w.U.u i)) + d t (some i)) (f : w.S.A) :
    π 1 f = eval σ (d 1) (TaylorPoint.chartSeries w.U w.M.q f) := by
  obtain ⟨z, hz, h⟩ := w.first_corner
  have inside (t) (i) : ‖d t i‖ < ‖z i‖ :=
    (below t i).trans_lt (((w.strict_point room u).1 i).trans_eq (hz i).symm)
  have corner (f) : Absolute σ z (TaylorPoint.chartSeries w.U w.M.q f) := by
    have H := h (algebraMap w.S.C.B w.M.F.A (algebraMap w.S.A w.S.C.B f))
    rw [(w.γ 0).2.base] at H
    exact H
  have abs (t) (f) : Absolute σ (d t) (TaylorPoint.chartSeries w.U w.M.q f) := by
    have hr : ∀ i ∈ (TaylorPoint.chartSeries w.U w.M.q f).support, ∀ j, d t j = 0 → 0 ≤ i j :=
      fun i hi j _ => TaylorPoint.support_chartSeries w.U w.M.q f i hi j
    obtain ⟨m, hm, hb⟩ := (corner f).normalSeriesAt (inside t) hr
    exact ⟨hr, hm.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => (hb.self_of_nhds i).2⟩
  let ρ t := TaylorPoint.point w.U w.M.q σ (d t) (abs t)
  have cρ (f) : Continuous fun t => ρ t f := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have he : ContinuousAt (fun v => eval σ v (TaylorPoint.chartSeries w.U w.M.q f)) (d t) :=
      ((corner f).holomorphic (inside t) (abs t f).regular).continuousAt
    exact he.comp (f := d) (x := t) hd.continuousAt
  have eq := EtaleLift.eqOn_of_coords w.U isPreconnected_univ
    (fun f => (cρ f).continuousOn) (fun f => (cont f).continuousOn)
    (fun t _ i => (TaylorPoint.eval_chartSeries_u w.U w.M.q σ (d t) i).trans (coord t i).symm)
    (Set.mem_univ 0) (RingHom.ext fun f => (start f).symm)
  exact (RingHom.congr_fun (eq (Set.mem_univ 1)) f).symm

end Helpers

/-- The point seen by the horizontal chart agrees on the whole
base ring with the evaluation of the first formal marking. -/
theorem TablePoint.Motion.disk_foot (μ : a.Motion ev χ)
    (zero : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    (D : CuspLine.DiskLift ev C b χ Z δ)
    (room : w.Room) (wet : w.Wet) (small : Real.exp (-ℓ.S true) ≤ δ)
    (x : Circle) :
    (D.a (swirl (ℓ.S true) (DiagramBounds.pair x 1))).comp a.table.base.toRingHom = Wire.foot wet x := by
  set u := DiagramBounds.pair x 1
  set s := swirl (ℓ.S true) u
  let v := subPt w.s σ (w.palette u)
  have he (p : R[X]) : ev (algebraMap R[X] J.A p) = Polynomial.eval 0 p :=
    RingHom.congr_fun zero p
  have baxis : a.table.base.toRingHom (w.U.u 0) = algebraMap R[X] J.A X := μ.axis
  have bpass (i : Fin w.U.g) : a.table.base.toRingHom (w.U.u i.succ) =
      algebraMap R[X] J.A (Polynomial.C (μ.h i)) := μ.pass i
  have origin : σ (w.M.q (w.U.u 0)) = 0 := by
    rw [← RingHom.comp_apply σ w.M.q, ← μ.start, RingHom.comp_apply, RingHom.comp_apply, baxis,
      he, Polynomial.eval_X, map_zero]
  have init (i : Fin w.U.g) : σ (w.M.q (w.U.u i.succ)) = μ.b₀ i + μ.z₀ i := by
    rw [← RingHom.comp_apply σ w.M.q, ← μ.start, RingHom.comp_apply, RingHom.comp_apply, bpass,
      he, Polynomial.eval_C, μ.coords μ.z₀ μ.zero]
  have moved (i : Fin w.U.g) : μ.z₁ i = μ.z₀ i + v (some i.succ) := by
    rw [μ.move, RoomCap.passive_eq w μ.u u i]
  have face₀ : w.facePt u (some 0) = 0 := by simp [Wire.facePt]
  have face (i : Fin w.U.g) : w.facePt u (some i.succ) = v (some i.succ) := by
    simp [Wire.facePt, Fin.succ_ne_zero, v]
  have face_le (i) : ‖w.facePt u i‖ ≤ ‖v i‖ := by
    cases i with
    | none => simp [Wire.facePt]
    | some i => by_cases h : i = 0 <;> simp [Wire.facePt, h, v]
  -- the passive segment
  let γ (t : unitInterval) := (1 - (t : ℝ)) • μ.z₀ + (t : ℝ) • μ.z₁
  have mem (t) : γ t ∈ closedBall 0 μ.η := convex_closedBall (0 : Fin w.U.g → ℂ) μ.η
    μ.zero μ.one (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have ct : Continuous γ := by unfold γ; fun_prop
  have passive_end (f : w.S.A) : χ (ev (a.table.base.toRingHom f)) =
      eval σ (w.facePt u) (TaylorPoint.chartSeries w.U w.M.q f) := by
    have h := taylor_end room u (d := fun t i => (t : ℝ) * w.facePt u i)
      (π := fun t => ((μ.q (γ t)).comp ev).comp a.table.base.toRingHom) ?_ ?_ ?_ ?_ ?_ f
    · simpa [γ, μ.end_eq] using h
    · exact continuous_pi fun i => by fun_prop
    · exact fun t i => (Transit.radial_size _ t).trans (face_le i)
    · exact fun f => (μ.cont _).comp_continuous ct mem
    · intro f
      have h0 : (fun i => (((0 : unitInterval) : ℝ) : ℂ) * w.facePt u i) = 0 := by
        funext i
        simp
      show μ.q (γ 0) (ev (a.table.base.toRingHom f)) =
        eval σ (fun i => (((0 : unitInterval) : ℝ) : ℂ) * w.facePt u i) _
      rw [h0, TaylorPoint.eval_chartSeries_zero, show γ 0 = μ.z₀ by simp [γ]]
      exact RingHom.congr_fun μ.start f
    · intro t i
      show μ.q (γ t) (ev (a.table.base.toRingHom (w.U.u i))) =
        σ (w.M.q (w.U.u i)) + ((t : ℝ) : ℂ) * w.facePt u (some i)
      cases i using Fin.cases with
      | zero => rw [baxis, he, Polynomial.eval_X, map_zero, origin, face₀, mul_zero, add_zero]
      | succ j =>
        rw [bpass, he, Polynomial.eval_C, μ.coords _ (mem t), init, face]
        simp only [γ, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.ofReal_sub,
          Complex.ofReal_one, moved]
        ring
  -- the sampling segment
  have hs : ‖s‖ ≤ δ := (DiagramBounds.norm_swirl _ _).trans_le small
  have sample : v (some 0) = s := RoomCap.sample_value w u
  have sample_end (f : w.S.A) : D.a s (a.table.base.toRingHom f) =
      eval σ v (TaylorPoint.chartSeries w.U w.M.q f) := by
    have h := taylor_end room u (d := fun t i => w.facePt u i + (t : ℝ) * (v i - w.facePt u i))
      (π := fun t => (D.along s t).comp a.table.base.toRingHom) ?_ ?_ ?_ ?_ ?_ f
    · simpa [CuspLine.DiskLift.along] using h
    · exact continuous_pi fun i => by fun_prop
    · intro t i
      show ‖w.facePt u i + ((t : ℝ) : ℂ) * (v i - w.facePt u i)‖ ≤ ‖v i‖
      rcases i with _ | i
      · rw [show w.facePt u none = 0 from rfl, zero_add, sub_zero]
        exact Transit.radial_size _ t
      cases i using Fin.cases with
      | zero =>
        rw [face₀, zero_add, sub_zero]
        exact Transit.radial_size _ t
      | succ j => rw [face, sub_self, mul_zero, add_zero]
    · exact fun f => Tangent.continuous_points.mp (D.along_continuous hs) _
    · intro f
      have h0 : (fun i => w.facePt u i + (((0 : unitInterval) : ℝ) : ℂ) *
          (v i - w.facePt u i)) = w.facePt u := by
        funext i
        simp
      show D.along s 0 (a.table.base.toRingHom f) = eval σ (fun i => w.facePt u i +
        (((0 : unitInterval) : ℝ) : ℂ) * (v i - w.facePt u i)) _
      rw [h0, D.along_zero, RingHom.comp_apply]
      exact passive_end f
    · intro t i
      have hst : ‖((t : ℝ) : ℂ) * s‖ ≤ δ := (Transit.radial_size s t).trans hs
      show D.a (((t : ℝ) : ℂ) * s) (a.table.base.toRingHom (w.U.u i)) = σ (w.M.q (w.U.u i)) +
        (w.facePt u (some i) + ((t : ℝ) : ℂ) * (v (some i) - w.facePt u (some i)))
      cases i using Fin.cases with
      | zero =>
        rw [baxis, D.coord _ hst, Polynomial.eval₂_X, origin, face₀, sample]
        ring
      | succ j =>
        rw [bpass, D.coord _ hst, Polynomial.eval₂_C, ← RingHom.congr_fun μ.end_eq,
          μ.coords _ μ.one, moved, init, face]
        ring
  -- the foot
  refine RingHom.ext fun f => ?_
  have hfoot : Wire.foot wet x f = eval σ (w.palette u)
      (w.s.run ((w.γ 0).1 (algebraMap w.S.C.B w.M.F.A (algebraMap w.S.A w.S.C.B f)))) := rfl
  rw [RingHom.comp_apply, sample_end f, hfoot,
    (((w.strict_point room u).2 0 _).value (w.rooted 0 _)).2, (w.γ 0).2.base]
  rfl

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
