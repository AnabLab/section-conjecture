import SectionConjecture.LogBound.LocalSplitting.PairPatch
import SectionConjecture.LogBound.TraceCharts.Centred
import SectionConjecture.LogBound.TraceCharts.EtaleLift

/-!
# The local left branch at a fixed complex embedding

Trperiod 982–1013 and trmean 316–323. Realize the prescribed slot
increments through the original augmentation. The resulting family
reads all functions of the original chart on a common neighbourhood.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open SAV AV Filter Topology Division InverseChart MvPolynomial

variable {k : Type} [Field k] [Algebra k ℂ]

/-- Invert the étale coordinates through a given complex point. -/
theorem EtaleLift.exists_branch {B I : Type} [CommRing B] [Algebra k B] [Fintype I]
    (a : I → B) (ha : (aeval (R := k) a).toRingHom.Etale) (x : B →ₐ[k] ℂ) :
    ∃ v : (I → ℂ) → B →ₐ[k] ℂ, v 0 = x ∧ ∀ᶠ z in 𝓝 0,
      (∀ i, v z (a i) = x (a i) + z i) ∧ ∀ r, AnalyticAt ℂ (fun w => v w r) z := by
  classical
  let p (z : I → ℂ) := aeval (R := k) fun i => x (a i) + z i
  have hp : ∀ᶠ z in 𝓝 (0 : I → ℂ), ∀ r, AnalyticAt ℂ (fun w => (p w).toRingHom r) z := by
    refine Eventually.of_forall fun z r => ?_
    change AnalyticAt ℂ (fun w : I → ℂ => p w r) z
    simp only [p, aeval_def]
    refine analyticOnNhd_eval₂ (U := Set.univ) (algebraMap k ℂ)
      (u := fun i (w : I → ℂ) => x (a i) + w i) ?_ r z (Set.mem_univ _)
    exact fun i w _ => analyticAt_const.add
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i).analyticAt w)
  have hx : x.comp (aeval (R := k) a) = p 0 := by
    ext i
    simp [p]
  let _ := (aeval (R := k) a).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial I k) B := ha
  obtain ⟨b, hb, h, -⟩ := EtaleLift.exists_lift (T := B) (P := MvPolynomial I k)
    (p := fun z => (p z).toRingHom) hp x.toRingHom (DFunLike.congr_fun hx)
  let v (z : I → ℂ) : B →ₐ[k] ℂ :=
    if e : ∀ c, b z (algebraMap k B c) = algebraMap k ℂ c then
      { toRingHom := b z, commutes' := e }
    else x
  have hv : ∀ᶠ z in 𝓝 0, (v z).toRingHom = b z := by
    filter_upwards [h] with z hz
    have e (c) : b z (algebraMap k B c) = algebraMap k ℂ c := by
      have e' := hz.1 (C c)
      change b z (aeval a (C c)) = p z (C c) at e'
      simpa only [p, aeval_C] using e'
    unfold v
    rw [dite_eq_left e]
  refine ⟨v, AlgHom.ext (RingHom.congr_fun (hv.self_of_nhds.trans hb)), ?_⟩
  filter_upwards [h, hv, hv.eventually_nhds] with z hz hvz hnear
  refine ⟨fun i => ?_, fun r => (hz.2 r).congr (hnear.mono fun w hw => RingHom.congr_fun hw.symm r)⟩
  have he := hz.1 (X i)
  change b z (aeval (R := k) a (X i)) = p z (X i) at he
  simp only [← hvz, p, aeval_X] at he
  exact he

variable {G : AbVar k} (T : OriginChart G) {σ : Type} {u : σ → T.R}
  (ν : Parameters T.origin u)

/-- Lift a holomorphic tuple of increments in the designated ordinary
slots. Restrict the lift from the principal open back to the full
chart ring. -/
theorem exists_left_branch {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z₀ : E} (d : E → ν.J → ℂ) (hd : AnalyticAt ℂ d z₀) (h₀ : d z₀ = 0) :
    ∃ v : E → T.R →ₐ[k] ℂ, v z₀ = T.atZero ℂ ∧ ∀ᶠ z in 𝓝 z₀,
      (∀ j, v z (u (ν.index j)) = algebraMap k ℂ (T.origin (u (ν.index j))) + d z j) ∧
      ∀ r, AnalyticAt ℂ (fun w => v w r) z := by
  have := smooth T
  obtain ⟨f, hf, hν⟩ := exists_formalChart (z := u ∘ ν.index) ν.basis ν.selected
  have : Algebra.FinitePresentation k (Localization.Away f) := .trans k T.R _
  let i := IsScalarTower.toAlgHom k T.R (Localization.Away f)
  let b := Fractions.lift f T.origin (isUnit_iff_ne_zero.mpr hf)
  let x := (Algebra.ofId k ℂ).comp b
  have hx : x.comp i = T.atZero ℂ := by
    unfold x b
    rw [AlgHom.comp_assoc, Fractions.lift_comp]
    rfl
  obtain ⟨v, hv, h⟩ := EtaleLift.exists_branch _ (etale_aeval hν) x
  refine ⟨fun z => (v (d z)).comp i, by simp only [h₀, hv, hx], ?_⟩
  have ht : Tendsto d (𝓝 z₀) (𝓝 0) := h₀ ▸ hd.continuousAt.tendsto
  filter_upwards [ht.eventually h, hd.eventually_analyticAt] with z hz hdz
  refine ⟨fun j => ?_, fun r => (hz.2 (i r)).comp hdz⟩
  exact (hz.1 j).trans (congrArg (· + d z j) (DFunLike.congr_fun hx _))

end SectionConjecture.LogBound.TraceCharts
