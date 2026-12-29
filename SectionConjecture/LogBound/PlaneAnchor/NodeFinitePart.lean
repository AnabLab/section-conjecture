import SectionConjecture.LogBound.PlaneAnchor.AxesIntegral
import SectionConjecture.LogBound.PlaneAnchor.BranchAxis
import SectionConjecture.LogBound.PlaneAnchor.LocalBlocks

/-!
# The finite part of a nodal crossing on the original return

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721, freeze the coefficients
and the base point and vary just the smoothing parameter. In a neighbourhood
of each node the weighted periods are differences of a single function
of the two chart coordinates. Thus the integral in the original clock is
recovered even when a return passes through the node more than once.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Filter Metric Topology MeasureTheory Set MvPolynomial Matrix

variable {S G J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {p : S} {g : G}

namespace PeriodBlock

variable {Z : Type} {q : Z} (D : PeriodBlock J (p, g, (0 : ℂ)) (fun y => y.2.2) q)

/-- Keep the actual densities on the time axis and the value at the
reference point. No regularity of the reference family is needed. -/
def timeSlice : PeriodBlock J (0 : ℂ) id (0 : ℂ) where
  size := D.size
  density j i z := D.density j i (p, g, z)
  finitePart j i z := D.finitePart j i (p, g, z)
  slope j i z := D.slope j i (p, g, z)
  reference j i _ := D.reference j i q
  expansion j i := by
    have h : AnalyticAt ℂ (fun z : ℂ => (p, g, z)) 0 :=
      analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
    have e := D.expansion j i
    exact ⟨e.regular.comp_of_eq h rfl, e.slope.comp_of_eq h rfl,
      h.continuousAt.tendsto.eventually e.formula⟩
  agree j i := D.agree j i

/-- The reference contribution is unchanged at the origin. -/
theorem timeSlice_total (j : J) : D.timeSlice.total j 0 = D.total j q := rfl

/-- The affine chain may be used without changing any of its pieces. -/
theorem timeSlice_forms (z τ : ℂ) : D.timeSlice.forms z τ = D.forms (p, g, z) τ := rfl

end PeriodBlock

namespace Node

variable {F : Pencil S G} {a : S → ℂ × ℂ} {C : Chart S G}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {f P Q D : MvPolynomial (Fin 2) ℂ}

/-- The two axis coordinates on the central plane. -/
def Chart.faceUV (C : Chart S G) (p : S) (g : G) (z : ℂ × ℂ) : ℂ × ℂ :=
  C.uv ((p, g, 0), z)

/-- Read the central fibre in axes of arbitrarily small radius. -/
theorem Chart.At.central_patch (hc : C.At F p a g) {r : ℝ} (hr : 0 < r) :
    ∃ O : Set (ℂ × ℂ), IsOpen O ∧ a p ∈ O ∧ AnalyticOnNhd ℂ (C.faceUV p g) O ∧
      ∀ z ∈ O, let b := C.faceUV p g z
        ‖b.1‖ < r ∧ ‖b.2‖ < r ∧ C.xy ((p, g, 0), b) = z ∧
          F.equation ((p, g, 0), z) = b.1 * b.2 := by
  have h : AnalyticAt ℂ (fun z : ℂ × ℂ => ((p, g, (0 : ℂ)), z)) (a p) :=
    analyticAt_const.prod analyticAt_id
  have hu : AnalyticAt ℂ (C.faceUV p g) (a p) :=
    hc.forward.comp_of_eq h rfl
  have ht : Tendsto (C.faceUV p g) (𝓝 (a p)) (𝓝 0) := by
    have h₀ : C.faceUV p g (a p) = 0 := hc.origins.self_of_nhds
    rw [← h₀]
    exact hu.continuousAt.tendsto
  have ht' : Tendsto (fun z => ((p, g, (0 : ℂ)), C.faceUV p g z))
      (𝓝 (a p)) (𝓝 ((p, g, 0), 0)) := tendsto_const_nhds.prodMk_nhds ht
  have hb : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball 0 r := ball_mem_nhds _ hr
  have small : ∀ᶠ z in 𝓝 (a p), AnalyticAt ℂ (C.faceUV p g) z ∧
      ‖(C.faceUV p g z).1‖ < r ∧ ‖(C.faceUV p g z).2‖ < r ∧
      C.xy ((p, g, 0), C.faceUV p g z) = z ∧
      F.equation ((p, g, 0), z) = (C.faceUV p g z).1 * (C.faceUV p g z).2 := by
    filter_upwards [hu.eventually_analyticAt, ht.fst_nhds.eventually hb,
      ht.snd_nhds.eventually hb, h.continuousAt.tendsto.eventually hc.left,
      ht'.eventually hc.equation] with z ha h₁ h₂ hl he
    change C.xy ((p, g, 0), C.faceUV p g z) = z at hl
    refine ⟨ha, mem_ball_zero_iff.mp h₁, mem_ball_zero_iff.mp h₂, hl, ?_⟩
    change F.equation ((p, g, 0), C.xy ((p, g, 0), C.faceUV p g z)) =
      (C.faceUV p g z).1 * (C.faceUV p g z).2 - 0 * C.h (p, g, 0) at he
    rwa [hl, zero_mul, sub_zero] at he
  obtain ⟨ρ, hρ, ok⟩ := Metric.eventually_nhds_iff_ball.mp small
  exact ⟨ball (a p) ρ, isOpen_ball, mem_ball_self hρ,
    fun z hz => (ok z hz).1, fun z hz => (ok z hz).2⟩

variable [Fintype J]

/-- A common primitive on both axes for the specified combination of
columns. The neighbourhood is chosen before the cuts and the logarithms. -/
structure Chart.CentralPrimitive (C : Chart S G) (F : Pencil S G) (p : S) (g : G)
    (o : ℂ × ℂ) (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ) (w : J → ℂ)
    (P Q : MvPolynomial (Fin 2) ℂ) where
  r : ℝ
  pos : 0 < r
  O : Set (ℂ × ℂ)
  isOpen : IsOpen O
  centre : o ∈ O
  small : ∀ z ∈ O, ‖(C.faceUV p g z).1‖ < r ∧ ‖(C.faceUV p g z).2‖ < r
  value : ℂ × ℂ → ℂ
  crossing : ∀ {u v c : ℂ}, ‖u‖ < r → ‖v‖ < r → ∀ R : Reading C p g B u v c,
    (∑ j, R.slope j (p, g, 0) * w j) = 0 ∧
    (∑ j, R.finitePart j (p, g, 0) * w j) = value (0, v) - value (u, 0)
  integral : ∀ {l b : ℝ} {xy : ℝ → Fin 2 → ℂ}, let z := fun t => (xy t 0, xy t 1)
    ContDiffOn ℝ 1 z (uIcc l b) → MapsTo z (uIcc l b) O →
    (∀ t ∈ uIoo l b, F.equation ((p, g, 0), z t) = 0) →
    let H := fun t => eval (xy t) P * deriv (fun s => xy s 0) t +
      eval (xy t) Q * deriv (fun s => xy s 1) t
    IntervalIntegrable H volume l b ∧
      (∫ t in l..b, H t) = value (C.faceUV p g (z b)) - value (C.faceUV p g (z l))

set_option maxHeartbeats 400000 in
/-- A single weighted primitive works on an open neighbourhood of the node.
The two coordinate functions need only be differentiated on the original
closed subinterval. -/
theorem Chart.At.central_primitive [FiniteDimensional ℂ S] [FiniteDimensional ℂ G]
    (hc : C.At F p a g) (hf : F.Nodal p a)
    (he : ∀ z : ℂ × ℂ, F.equation ((p, g, 0), z) = eval ![z.1, z.2] f)
    (hb : ∀ z : ℂ × ℂ, (∑ j, B j ((p, g, 0), z) * w j) =
      eval ![z.1, z.2] (P * pderiv 1 f - Q * pderiv 0 f + D * f))
    (d : ∀ j, Split (pulled (parameterEquiv (S × G × ℂ)) (p, g, 0) (C.density (B j)))) :
    Nonempty (C.CentralPrimitive F p g (a p) B w P Q) := by
  obtain ⟨s, U, V, hs, derivs, read⟩ := hc.branch_primitive (B := B) (w := w) hf he hb d
  let X := fun t : ℂ => C.xy ((p, g, 0), t, 0)
  let Y := fun t : ℂ => C.xy ((p, g, 0), 0, t)
  have hX : AnalyticAt ℂ X 0 :=
    hc.inverse.comp_of_eq (ExactAxes.analyticAt_axis (p, g, 0) 0) rfl
  have hY : AnalyticAt ℂ Y 0 :=
    hc.swap.inverse.comp_of_eq (ExactAxes.analyticAt_axis (p, g, 0) 0) rfl
  obtain ⟨r, hr, ok⟩ := Metric.eventually_nhds_iff_ball.mp
    (hX.eventually_analyticAt.and (hY.eventually_analyticAt.and
      (show ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball 0 s from ball_mem_nhds _ hs)))
  have small (z : ℂ) (hz : ‖z‖ < r) : ‖z‖ < s :=
    mem_ball_zero_iff.mp (ok z (mem_ball_zero_iff.mpr hz)).2.2
  obtain ⟨O, ho, ha, hφ, patch⟩ := hc.central_patch hr
  let W := fun z : ℂ × ℂ => U z.1 + V z.2
  refine ⟨⟨r, hr, O, ho, ha, fun z hz => ⟨(patch z hz).1, (patch z hz).2.1⟩, W, ?_, ?_⟩⟩
  · intro u v c hu hv R
    obtain ⟨hz, h⟩ := read (small u hu) (small v hv) R
    refine ⟨hz, h.trans ?_⟩
    change U 0 - U u + (V v - V 0) = U 0 + V v - (U u + V 0)
    abel
  · intro l b xy z hz hm heq H
    let uv := C.faceUV p g ∘ z
    have huv : ContDiffOn ℝ 1 uv (uIcc l b) :=
      (hφ.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace.comp hz hm
    have dU : ∀ t ∈ ball 0 r, HasDerivAt U (branchForm P Q X t) t :=
      fun t ht => (derivs t (small t (mem_ball_zero_iff.mp ht))).1
    have dV : ∀ t ∈ ball 0 r, HasDerivAt V (branchForm P Q Y t) t :=
      fun t ht => (derivs t (small t (mem_ball_zero_iff.mp ht))).2
    have mu : MapsTo (fun t => (uv t).1) (uIcc l b) (ball 0 r) :=
      fun t ht => mem_ball_zero_iff.mpr (patch _ (hm ht)).1
    have mv : MapsTo (fun t => (uv t).2) (uIcc l b) (ball 0 r) :=
      fun t ht => mem_ball_zero_iff.mpr (patch _ (hm ht)).2.1
    have axes (t : ℝ) (ht : t ∈ uIoo l b) :
        (xy t = ![(X (uv t).1).1, (X (uv t).1).2] ∧ (uv t).2 = 0) ∨
        (xy t = ![(Y (uv t).2).1, (Y (uv t).2).2] ∧ (uv t).1 = 0) := by
      have left : C.xy ((p, g, 0), uv t) = z t :=
        (patch _ (hm (Ioo_subset_Icc_self ht))).2.2.1
      have zero : (uv t).1 * (uv t).2 = 0 :=
        (patch _ (hm (Ioo_subset_Icc_self ht))).2.2.2.symm.trans (heq t ht)
      have coord (y : ℂ × ℂ) (e : y = z t) : xy t = ![y.1, y.2] := by
        rw [e]
        funext i
        fin_cases i <;> rfl
      rcases mul_eq_zero.mp zero with hu | hv
      · have e : (0, (uv t).2) = uv t := Prod.ext hu.symm rfl
        exact .inr ⟨coord (Y (uv t).2) (by unfold Y; rw [e]; exact left), hu⟩
      · have e : ((uv t).1, 0) = uv t := Prod.ext rfl hv.symm
        exact .inl ⟨coord (X (uv t).1) (by unfold X; rw [e]; exact left), hv⟩
    obtain ⟨hi, eh⟩ := axes_integral (xy := xy) (X := X) (Y := Y) (r := r)
      (P := P) (Q := Q) (U := U) (V := V) (a := l) (b := b)
      (fun t ht => (ok t ht).1) (fun t ht => (ok t ht).2.1) rfl dU dV
      huv.fst huv.snd mu mv axes
    refine ⟨hi, eh.trans ?_⟩
    change U (uv b).1 - U (uv l).1 + (V (uv b).2 - V (uv l).2) =
      U (uv b).1 + V (uv b).2 - (U (uv l).1 + V (uv l).2)
    abel

namespace Chart.CentralPrimitive

variable {o : ℂ × ℂ} (M : C.CentralPrimitive F p g o B w P Q)
    {u v c : ℂ} {C₀ : Chart S G}
    (R : Reading C p g B u v c) (R₀ : Reading C₀ p 0 B u v c)
    (agree : ∀ j, R.finitePart j (p, g, 0) = R₀.finitePart j (p, 0, 0))

/-- This uses the actual period block of the moving crossing. At zero
free coefficient one can take both readings equal. -/
theorem crossing_value (hu : ‖u‖ < M.r) (hv : ‖v‖ < M.r) :
    (fun j => (R.crossingBlock R₀ agree).timeSlice.total j 0) ⬝ᵥ w =
      M.value (0, v) - M.value (u, 0) := by
  refine Eq.trans ?_ (M.crossing hu hv R).2
  change (∑ j, (R.crossingBlock R₀ agree).total j (p, 0, 0) * w j) = _
  exact Finset.sum_congr rfl fun j _ => congrArg (· * w j)
    ((R.crossing_total R₀ agree j _).trans (agree j).symm)

/-- A crossing from the first to the second branch accounts for the
entire central integral between the cuts. -/
theorem crossing_integral {l b : ℝ} {xy : ℝ → Fin 2 → ℂ} :
    let z := fun t => (xy t 0, xy t 1)
    ContDiffOn ℝ 1 z (uIcc l b) → MapsTo z (uIcc l b) M.O →
    (∀ t ∈ uIoo l b, F.equation ((p, g, 0), z t) = 0) →
    C.faceUV p g (z l) = (u, 0) → C.faceUV p g (z b) = (0, v) →
    let H := fun t => eval (xy t) P * deriv (fun s => xy s 0) t +
      eval (xy t) Q * deriv (fun s => xy s 1) t
    IntervalIntegrable H volume l b ∧
      (fun j => (R.crossingBlock R₀ agree).timeSlice.total j 0) ⬝ᵥ w = ∫ t in l..b, H t := by
  intro z hz hm he ha hb H
  have hu := (M.small _ (hm left_mem_uIcc)).1
  have hv := (M.small _ (hm right_mem_uIcc)).2
  rw [ha] at hu
  rw [hb] at hv
  obtain ⟨hi, hi'⟩ := M.integral (l := l) (b := b) (xy := xy) hz hm he
  refine ⟨hi, (M.crossing_value R R₀ agree hu hv).trans ?_⟩
  rw [ha, hb] at hi'
  exact hi'.symm

end Chart.CentralPrimitive

end Node

end SectionConjecture.LogBound.PlaneAnchor
