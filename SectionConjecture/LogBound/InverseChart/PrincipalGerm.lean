import SectionConjecture.LogBound.TraceCharts.ChartGerm

/-!
# Identifying a germ on the principal parameter chart

Trperiod 981–1013 and trmean 316–323. At a common point in the
principal open of the selected slots, agreement of these slots
suffices to identify continuous germs, at any distance from the origin.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

open Filter Topology MvPolynomial

variable {k R σ : Type} [Field k] [CommRing R] [Algebra k R] [Algebra k ℂ]
  [Algebra.FinitePresentation k R] {q : R →ₐ[k] k} {u : σ → R}

/-- The selected coordinates determine a continuous germ through any
point of the principal open on which they are étale coordinates. -/
theorem Parameters.eq_germ_of_chart (ν : Parameters q u) {f : R}
    (hf : (algebraMap k (Localization.Away f)).FormalChart
      (algebraMap R (Localization.Away f) ∘ (u ∘ ν.index)))
    {Y : Type} [TopologicalSpace Y] {y : Y}
    (v w : Y → R →ₐ[k] ℂ) (hv : ∀ r, ContinuousAt (fun z => v z r) y)
    (hw : ∀ r, ContinuousAt (fun z => w z r) y) (h : v y = w y)
    (h₀ : v y f ≠ 0)
    (he : ∀ᶠ z in 𝓝 y, ∀ i, v z (u (ν.index i)) = w z (u (ν.index i))) :
    ∀ᶠ z in 𝓝 y, v z = w z := by
  classical
  let B := Localization.Away f
  let i := algebraMap R B
  let lift (a : R →ₐ[k] ℂ) : B →+* ℂ :=
    if ha : a f ≠ 0 then IsLocalization.Away.lift f
      (isUnit_iff_ne_zero.mpr (show a.toRingHom f ≠ 0 from ha))
    else IsLocalization.Away.lift f (isUnit_iff_ne_zero.mpr (show (v y).toRingHom f ≠ 0 from h₀))
  have lift_eq (a : R →ₐ[k] ℂ) (ha : a f ≠ 0) (r : R) : lift a (i r) = a r := by
    dsimp only [lift]
    rw [dite_eq_left ha]
    exact IsLocalization.Away.lift_eq f _ r
  have cont (a : Y → R →ₐ[k] ℂ) (ha : ∀ r, ContinuousAt (fun z => a z r) y)
      (hₐ : a y f ≠ 0) (b : B) : ContinuousAt (fun z => lift (a z) b) y := by
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj f b
    refine ((ha r).div ((ha f).pow n) (pow_ne_zero _ hₐ)).congr_of_eventuallyEq ?_
    filter_upwards [(ha f).eventually_ne hₐ] with z hz
    apply (eq_div_iff (pow_ne_zero n hz)).mpr
    have hx := congrArg (lift (a z)) hr
    rwa [map_mul, map_pow, lift_eq _ hz, lift_eq _ hz] at hx
  have hw₀ : w y f ≠ 0 := h ▸ h₀
  have : Algebra.FinitePresentation k B := .trans k R _
  let π := (aeval (R := k) (i ∘ (u ∘ ν.index))).toRingHom
  have hπ : ∀ᶠ z in 𝓝 y, (lift (v z)).comp π = (lift (w z)).comp π := by
    filter_upwards [he, (hv f).eventually_ne h₀, (hw f).eventually_ne hw₀] with z hz hvz hwz
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
    · have hc : π (C c) = i (algebraMap k R c) :=
        (aeval_C _ c).trans (IsScalarTower.algebraMap_apply k R B c)
      rw [RingHom.comp_apply, RingHom.comp_apply, hc, lift_eq _ hvz, lift_eq _ hwz,
        AlgHom.commutes, AlgHom.commutes]
    · have hx : π (X j) = i (u (ν.index j)) := aeval_X _ j
      rw [RingHom.comp_apply, RingHom.comp_apply, hx, lift_eq _ hvz, lift_eq _ hwz, hz j]
  have hh := TraceCharts.EtaleLift.eq_germ π (etale_aeval hf)
    (v := lift ∘ v) (w := lift ∘ w) (cont v hv h₀) (cont w hw hw₀) (congrArg lift h) hπ
  filter_upwards [hh, (hv f).eventually_ne h₀, (hw f).eventually_ne hw₀] with z hz hvz hwz
  refine AlgHom.ext fun r => ?_
  exact (lift_eq _ hvz r).symm.trans ((RingHom.congr_fun hz (i r)).trans (lift_eq _ hwz r))

end SectionConjecture.LogBound.InverseChart
