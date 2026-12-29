import SectionConjecture.LogBound.TraceCharts.LeftBranch

/-!
# The left inverse near a varying embedding

Trperiod 981–1013 and trmean 316–323. An étale inverse at one
complex origin works on a neighbourhood of the embedding and the
increments together. At every nearby embedding the inverse starts
at the corresponding origin and varies holomorphically in the slots.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open SAV AV Filter Topology Division InverseChart MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

variable {F k : Type} [Field F] [Field k] [Algebra F k] {σ : F →+* ℂ}

/-- Local inversion in the slots with a continuous family of coefficient
embeddings over a fixed ground field. -/
theorem EtaleLift.exists_uniform_branch {B I : Type} [CommRing B] [Algebra k B] [Fintype I]
    (a : I → B) (ha : (aeval (R := k) a).toRingHom.Etale) (x : B →ₐ[k] k)
    (θ₀ : Sol σ k) :
    ∃ v : Sol σ k → (I → ℂ) → B →+* ℂ,
      (∀ᶠ θ in 𝓝 θ₀, v θ 0 = θ.toRingHom.comp x.toRingHom) ∧
      ∀ᶠ z in 𝓝 (θ₀, (0 : I → ℂ)),
        (v z.1 z.2).comp (algebraMap k B) = z.1.toRingHom ∧
        (∀ i, v z.1 z.2 (a i) = z.1 (x (a i)) + z.2 i) ∧
        (∀ r, ContinuousAt (fun y : Sol σ k × (I → ℂ) => v y.1 y.2 r) z) ∧
        ∀ r, AnalyticAt ℂ (fun w => v z.1 w r) z.2 := by
  let _ := (aeval (R := k) a).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial I k) B := ha
  let t (θ : Sol σ k) : Sol (algebraMap ℤ ℂ) B :=
    ⟨θ.toRingHom.comp x.toRingHom, fun _ => by simp⟩
  let p (z : Sol σ k × (I → ℂ)) : Sol (algebraMap ℤ ℂ) (MvPolynomial I k) :=
    ⟨eval₂Hom z.1.toRingHom (fun i => z.1 (x (a i)) + z.2 i), fun _ => by simp⟩
  have ht : Continuous t := (Sol.continuous_iff _).mpr fun r => Sol.continuous_apply (x r)
  have hp : Continuous p := by
    refine (Sol.continuous_iff _).mpr fun r => ?_
    simp only [p, Sol.coe_mk, coe_eval₂Hom]
    induction r using MvPolynomial.induction_on with
    | C c =>
      simp only [eval₂_C, Sol.coe_toRingHom]
      exact (Sol.continuous_apply c).comp continuous_fst
    | add f g hf hg =>
      simp only [eval₂_add]
      exact hf.add hg
    | mul_X f i hf =>
      simp only [eval₂_mul, eval₂_X]
      exact hf.mul (((Sol.continuous_apply _).comp continuous_fst).add
        ((continuous_apply _).comp continuous_snd))
  have hh (θ : Sol σ k) (z : I → ℂ) : HolAt (fun w => p (θ, w)) z := by
    refine Sol.regAt_iff.mpr (Eventually.of_forall fun w r => holAt_iff.mpr ?_)
    refine analyticOnNhd_eval₂ (U := Set.univ) θ.toRingHom
      (u := fun i (w : I → ℂ) => θ (x (a i)) + w i) ?_ r w (Set.mem_univ _)
    exact fun i w _ => analyticAt_const.add
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : I => ℂ) i).analyticAt w)
  have h₀ (θ : Sol σ k) : Sol.restrict (MvPolynomial I k) (t θ) = p (θ, 0) := by
    have h : (θ.toRingHom.comp x.toRingHom).comp (aeval (R := k) a).toRingHom =
        (p (θ, 0)).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_) <;> simp [p]
    exact Sol.ext (RingHom.congr_fun h)
  obtain ⟨_, ⟨f, hf, hfr, hrf⟩⟩ := Sol.holIsoAt_restrict (MvPolynomial I k) (t θ₀)
  rw [h₀] at hf hrf
  refine ⟨fun θ z => (f (p (θ, z))).toRingHom, ?_, ?_⟩
  · filter_upwards [(ht.tendsto θ₀).eventually hfr] with θ h
    rw [Function.comp_apply, h₀] at h
    exact congrArg Sol.toRingHom h
  · filter_upwards [(hp.tendsto (θ₀, 0)).eventually hrf,
      (hp.tendsto (θ₀, 0)).eventually hf.eventually] with z h hg
    have he (r : MvPolynomial I k) :
        f (p z) (aeval a r) = p z r := DFunLike.congr_fun h r
    refine ⟨RingHom.ext fun c => ?_, fun i => ?_, fun r => ?_, fun r => ?_⟩
    · have hc := he (C c)
      rw [aeval_C] at hc
      exact hc.trans (eval₂Hom_C _ _ _)
    · have hi := he (X i)
      rw [aeval_X] at hi
      exact hi.trans (eval₂Hom_X' _ _ _)
    · exact (Sol.continuous_apply r).continuousAt.comp (hg.continuousAt.comp hp.continuousAt)
    · have hhol := hg.comp (f := fun w => p (z.1, w)) (hh z.1 z.2)
      exact ((Sol.regAt_apply _ r).comp hhol).analyticAt

/-- Restriction of the local inverse to the ordinary chart at the
selected parameter slots. -/
theorem exists_uniform_left_branch {G : AbVar k} (T : OriginChart G) {ι : Type} {u : ι → T.R}
    (ν : Parameters T.origin u) (θ₀ : Sol σ k) :
    ∃ v : Sol σ k → (ν.J → ℂ) → T.R →+* ℂ,
      (∀ᶠ θ in 𝓝 θ₀, v θ 0 = θ.toRingHom.comp T.origin.toRingHom) ∧
      ∀ᶠ z in 𝓝 (θ₀, (0 : ν.J → ℂ)),
        (v z.1 z.2).comp (algebraMap k T.R) = z.1.toRingHom ∧
        (∀ i, v z.1 z.2 (u (ν.index i)) = z.1 (T.origin (u (ν.index i))) + z.2 i) ∧
        (∀ r, ContinuousAt (fun y : Sol σ k × (ν.J → ℂ) => v y.1 y.2 r) z) ∧
        ∀ r, AnalyticAt ℂ (fun w => v z.1 w r) z.2 := by
  have := smooth T
  obtain ⟨f, hf, hν⟩ := exists_formalChart (z := u ∘ ν.index) ν.basis ν.selected
  have : Algebra.FinitePresentation k (Localization.Away f) := .trans k T.R _
  let i := IsScalarTower.toAlgHom k T.R (Localization.Away f)
  let b := Fractions.lift f T.origin (isUnit_iff_ne_zero.mpr hf)
  have hb : b.comp i = T.origin := Fractions.lift_comp _ _ _
  obtain ⟨v, hv, h⟩ := EtaleLift.exists_uniform_branch _ (etale_aeval hν) b θ₀
  refine ⟨fun θ z => (v θ z).comp i.toRingHom, ?_, ?_⟩
  · filter_upwards [hv] with θ hθ
    rw [hθ, RingHom.comp_assoc, ← hb]
    rfl
  · filter_upwards [h] with z hz
    refine ⟨?_, fun j => ?_, fun r => hz.2.2.1 (i r), fun r => hz.2.2.2 (i r)⟩
    · rw [RingHom.comp_assoc]
      exact (congrArg (v z.1 z.2).comp i.comp_algebraMap).trans hz.1
    · exact (hz.2.1 j).trans
        (congrArg (· + z.2 j) (congrArg z.1 (DFunLike.congr_fun hb (u (ν.index j)))))

end SectionConjecture.LogBound.TraceCharts
