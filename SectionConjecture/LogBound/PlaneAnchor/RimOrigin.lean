import SectionConjecture.LogBound.PlaneAnchor.NodalCharts
import SectionConjecture.LogBound.PlaneAnchor.ReadingCylinder
import SectionConjecture.LogBound.PlaneAnchor.ReadingOrigin

/-!
# The positive waist at a single node

For trperiod, Lemma `lem:gen`, C2.13 of #2721, use a fixed pair of
cuts for every numerator. The rim of the resulting cylinder detects the
value of the numerator at the node up to one nonzero factor.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter Topology Set

private lemma vertical_det_ne {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (D : Y × ℂ × ℂ →L[ℂ] ℂ × ℂ) (inj : ∀ v : ℂ × ℂ, D (0, v) = 0 → v = 0) :
    (D (0, 1, 0)).1 * (D (0, 0, 1)).2 - (D (0, 0, 1)).1 * (D (0, 1, 0)).2 ≠ 0 := by
  let x := D (0, 1, 0)
  let y := D (0, 0, 1)
  have independent (b c : ℂ) (h : b • x + c • y = 0) : (b, c) = (0, 0) := by
    apply inj
    have e : ((0, b, c) : Y × ℂ × ℂ) =
        b • ((0, 1, 0) : Y × ℂ × ℂ) + c • ((0, 0, 1) : Y × ℂ × ℂ) := by
      simp [Prod.smul_mk]
    rw [e, map_add, map_smul, map_smul]
    exact h
  intro h
  change x.1 * y.2 - y.1 * x.2 = 0 at h
  have h₁ := independent y.1 (-x.1) (by
    apply Prod.ext
    · change y.1 * x.1 + -x.1 * y.1 = 0
      ring
    · change y.1 * x.2 + -x.1 * y.2 = 0
      linear_combination -h)
  have h₂ := independent y.2 (-x.2) (by
    apply Prod.ext
    · change y.2 * x.1 + -x.2 * y.1 = 0
      linear_combination h
    · change y.2 * x.2 + -x.2 * y.2 = 0
      ring)
  have hy : y = 0 := Prod.ext (Prod.mk.inj h₁).1 (Prod.mk.inj h₂).1
  have bad := inj (0, 1) hy
  exact one_ne_zero (show (1 : ℂ) = 0 from congrArg Prod.snd bad)

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [NormedAddCommGroup G] [NormedSpace ℂ G]
  {F : Pencil S G} {p : S} {a : S → ℂ × ℂ} {C : Chart S G} {g : G}

/-- The inverse chart on the ambient plane has invertible vertical derivative,
including at the singular point of the fibre. -/
theorem Chart.At.jacobian_ne_zero (hc : C.At F p a g) :
    jacobian (fun t => (C.xy t).1) (fun t => (C.xy t).2) ((p, g, 0), 0) ≠ 0 := by
  let z := ((p, g, (0 : ℂ)), (0 : ℂ × ℂ))
  let T (t : (S × G × ℂ) × ℂ × ℂ) := (t.1, C.xy t)
  have he : C.xy z = a p := hc.face.self_of_nhds.1
  have hf : DifferentiableAt ℂ C.uv (T z) := by
    unfold T
    rw [he]
    exact hc.forward.differentiableAt
  have hd := hc.inverse.differentiableAt.hasFDerivAt
  have ht := hf.hasFDerivAt.comp (f := T) z (hasFDerivAt_fst.prodMk hd)
  have eq : Prod.snd =ᶠ[𝓝 z] C.uv ∘ T := by
    filter_upwards [hc.right] with t h
    exact h.symm
  have left := (ht.congr_of_eventuallyEq eq).unique hasFDerivAt_snd
  rw [jacobian, hd.fst.fderiv, hd.snd.fderiv]
  apply vertical_det_ne (fderiv ℂ C.xy z)
  intro v hv
  have read : fderiv ℂ C.uv (T z) (0, fderiv ℂ C.xy z (0, v)) = v :=
    DFunLike.congr_fun left (0, v)
  rw [hv] at read
  exact read.symm.trans (map_zero _)

variable [FiniteDimensional ℂ S] [FiniteDimensional ℂ G] {J : Type} [Fintype J]
  {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}

/-- For trperiod, Lemma `lem:gen`, C2.13 of #2721. The slope is the
positive rim integral on all nearby smooth fibres. At the node it is the
numerator times the same nonzero oriented Jacobian for every column. -/
theorem Pencil.Nodal.rim_origin (hf : F.Nodal p a)
    (hb : ∀ j, AnalyticAt ℂ (B j) ((p, (0 : G), 0), a p)) :
    ∃ (C : Chart S G) (r : ℝ) (u v c α : ℂ) (R : Reading C p 0 B u v c),
      C.At F p a 0 ∧ 0 < r ∧ u ≠ 0 ∧ v ≠ 0 ∧ ‖u‖ < r ∧ ‖v‖ < r ∧ α ≠ 0 ∧
      (∀ j, R.slope j (p, 0, 0) = α * B j ((p, 0, 0), a p)) ∧
      ∀ᶠ y in 𝓝 (p, (0 : G), (0 : ℂ)), C.Window F y r ∧
        ∀ τ, Complex.exp (spin * τ) = y.2.2 → Nonempty (R.Realization F y τ) := by
  obtain ⟨A⟩ := hf.charts
  let C := A.chart 0
  have hc : C.At F p a 0 := A.valid 0
  obtain ⟨r, hr, box⟩ := hc.box hf isOpen_univ (mem_univ _)
  obtain ⟨D, s, hs, bound, expand⟩ := centred_expansions (parameterEquiv (S × G × ℂ))
    (fun j => hc.analyticAt_density (hb j)) (w := fun y => y.2.2)
    (analyticAt_snd.comp analyticAt_snd) rfl hc.unit
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hr hs)
  let u : ℂ := t
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hu' : ‖u‖ < min r s := by simpa [u, abs_of_pos ht] using ht'
  obtain ⟨hur, hus⟩ := lt_min_iff.mp hu'
  let c := Complex.log (C.h (p, 0, 0) / (u * u))
  have hlog : Complex.exp c = C.h (p, 0, 0) / (u * u) :=
    Complex.exp_log (div_ne_zero hc.nonzero (mul_ne_zero hu hu))
  obtain ⟨l, hl, hlc, hunit, hE⟩ := expand u u hus hus c hlog
  let R : Reading C p 0 B u u c :=
    ⟨l, _, _, hl, hlc, hunit, fun j => (hE j).1, fun j => (hE j).2⟩
  let α := spin * jacobian (fun t => (C.xy t).1) (fun t => (C.xy t).2) ((p, 0, 0), 0)
  have nonzero : spin ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  refine ⟨C, r, u, u, c, α, R, hc, hr, hu, hu, hur, hur,
    mul_ne_zero nonzero hc.jacobian_ne_zero, ?_, ?_⟩
  · intro j
    have hj := hus.trans (bound j)
    have node : C.xy ((p, 0, 0), 0) = a p := hc.face.self_of_nhds.1
    rw [R.waist_origin hc.unit j (D j) hj hj]
    simp only [Chart.density, density, div_one, node, α]
    ring
  · filter_upwards [box, R.realize box hur.le hur.le] with y hy hy'
    exact ⟨hy.toWindow, hy'.2.2⟩

end SectionConjecture.LogBound.PlaneAnchor.Node
