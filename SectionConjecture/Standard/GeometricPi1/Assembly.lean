import SectionConjecture.Standard.GeometricPi1.ConstantDescent
import SectionConjecture.Standard.GeometricPi1.GaloisQuotients
import SectionConjecture.Standard.GeometricPi1.TwoTorsion

/-!
# The geometric fundamental group from its finite quotients

Suppose that for every curve function field over a countable algebraically closed field of
characteristic zero the unramified quotients are the finite quotients of some surface group. Then
`Δ_X` is the profinite completion of the surface group of genus `g`
(`nonempty_continuousMulEquiv_of_countable`): every finite quotient of `Δ_X` comes from a model
over countable constants, the elementary abelian `2`-quotients show that the surface group of
the model has genus `g`, and a topologically finitely generated profinite group is determined by
its finite quotients.
-/

open TauCeti

noncomputable section

namespace SectionConjecture.Standard.GeometricPi1

/-- `IsUnramifiedQuotient.exists_countable_model`, together with the base change back to `K`. -/
theorem IsUnramifiedQuotient.exists_countable {K L Q : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field L] [Algebra K L] [Group Q] (hL : IsCurveFunctionField K L)
    (h : IsUnramifiedQuotient K L Q) :
    ∃ (k L₀ : Type) (_ : Field k) (_ : Field L₀) (_ : Algebra k L₀), Countable k ∧
      IsAlgClosed k ∧ CharZero k ∧ IsCurveFunctionField k L₀ ∧ IsUnramifiedQuotient k L₀ Q ∧
      ∀ (Q' : Type) [Group Q'], IsUnramifiedQuotient k L₀ Q' → IsUnramifiedQuotient K L Q' := by
  obtain ⟨k, L₀, h1, h2, h3, h4, h5⟩ := h.exists_countable_model hL
  exact ⟨k, L₀, inferInstance, inferInstance, inferInstance, h1, h2, inferInstance, h3, h5,
    fun Q' _ hQ' ↦ hQ'.baseChange h3 hL h4⟩

variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]

/-- Every finite quotient of `Δ_X` is an unramified quotient over a model of the curve with
countable constants, all of whose unramified quotients are quotients of `Δ_X`. -/
theorem exists_countable_curve (hF : IsCurveFunctionField K F) {Q : Type} [Group Q]
    (hQ : IsFiniteContinuousQuotient (pi1Res K F).ker Q) :
    ∃ (k L : Type) (_ : Field k) (_ : Field L) (_ : Algebra k L), Countable k ∧ IsAlgClosed k ∧
      CharZero k ∧ IsCurveFunctionField k L ∧ IsUnramifiedQuotient k L Q ∧
      ∀ (Q' : Type) [Group Q'], IsUnramifiedQuotient k L Q' →
        IsFiniteContinuousQuotient (pi1Res K F).ker Q' := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K (Kbar K F)).injective
  have hB := isCurveFunctionField_geomField hF
  obtain ⟨k, L, _, _, _, h1, h2, h3, h4, h5, h6⟩ :=
    ((isFiniteContinuousQuotient_ker_pi1Res_iff hF Q).mp hQ).exists_countable hB
  exact ⟨k, L, _, _, _, h1, h2, h3, h4, h5, fun Q' _ hQ' ↦
    (isFiniteContinuousQuotient_ker_pi1Res_iff hF Q').mpr (h6 Q' hQ')⟩

/-- **Reduction to countable constants.** If the unramified quotients of the curve function
fields over countable algebraically closed fields are the finite quotients of surface groups,
then `Δ_X` is the profinite completion of `Γ_g`. -/
theorem nonempty_continuousMulEquiv_of_countable (hF : IsCurveFunctionField K F)
    (h : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] [Countable k] [IsAlgClosed k]
      [CharZero k], IsCurveFunctionField k L → ∃ h : ℕ, ∀ (Q : Type) [Group Q] [Finite Q],
        IsUnramifiedQuotient k L Q ↔ ∃ f : SurfaceGroup h →* Q, Function.Surjective f) :
    Nonempty ((pi1Res K F).ker ≃ₜ*
      ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (SurfaceGroup (genus K F)))) := by
  have hF0 : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have := compactSpace_ker_pi1Res K F
  have := totallyDisconnectedSpace_ker_pi1Res K F
  set g := genus K F
  -- For a finite quotient `P` of `Δ_X` that has `(ℤ/2)^{2g}` as a quotient, the model over
  -- countable constants has the surface group of genus `g`.
  have key (P : Type) [Group P] (hP : IsFiniteContinuousQuotient (pi1Res K F).ker P)
      (f : P →* ElemTwo (2 * g)) (hf : Function.Surjective f) :
      (∃ f : SurfaceGroup g →* P, Function.Surjective f) ∧
      ∀ (Q : Type) [Group Q] [Finite Q], (∃ f : SurfaceGroup g →* Q, Function.Surjective f) →
        IsFiniteContinuousQuotient (pi1Res K F).ker Q := by
    have : Finite P := hP.finite
    obtain ⟨k, L, _, _, _, _, _, _, hL, hPL, hup⟩ := exists_countable_curve hF hP
    obtain ⟨m, hm⟩ := h k L hL
    obtain ⟨u, hu⟩ := (hm P).mp hPL
    have h1 : 2 * g ≤ 2 * m :=
      (exists_surjective_surfaceGroup_iff m (2 * g)).mp ⟨f.comp u, hf.comp hu⟩
    have h2 : 2 * m ≤ 2 * g := (isFiniteContinuousQuotient_elemTwo_iff hF (2 * m)).mp
      (hup _ ((hm _).mpr ((exists_surjective_surfaceGroup_iff m (2 * m)).mpr le_rfl)))
    obtain rfl : m = g := by omega
    exact ⟨⟨u, hu⟩, fun Q _ _ hQ ↦ hup Q ((hm Q).mpr hQ)⟩
  have h2g : IsFiniteContinuousQuotient (pi1Res K F).ker (ElemTwo (2 * g)) :=
    (isFiniteContinuousQuotient_elemTwo_iff hF _).mpr le_rfl
  obtain ⟨e⟩ := nonempty_continuousMulEquiv_of_forall_isFiniteContinuousQuotient_iff
    (G := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (SurfaceGroup g)))
    (H := (pi1Res K F).ker) (isTopologicallyFinitelyGenerated_completion_surfaceGroup g)
    fun Q _ _ ↦ by
      rw [isFiniteContinuousQuotient_completion_iff]
      refine ⟨fun hQ ↦ (key _ h2g (.id _) Function.surjective_id).2 Q hQ, fun hQ ↦ ?_⟩
      -- the image of `Δ_X` in `Q × (ℤ/2)^{2g}`
      obtain ⟨_, a, ha, hao⟩ := hQ
      obtain ⟨_, b, hb, hbo⟩ := h2g
      let c := a.prod b
      have hP : IsFiniteContinuousQuotient (pi1Res K F).ker c.range := by
        refine ⟨inferInstance, c.rangeRestrict, c.rangeRestrict_surjective, ?_⟩
        rw [MonoidHom.ker_rangeRestrict, MonoidHom.ker_prod]
        exact hao.inter hbo
      obtain ⟨⟨u, hu⟩, -⟩ := key c.range hP ((MonoidHom.snd _ _).comp c.range.subtype) fun y ↦ by
        obtain ⟨x, rfl⟩ := hb y
        exact ⟨⟨c x, x, rfl⟩, rfl⟩
      refine ⟨((MonoidHom.fst _ _).comp c.range.subtype).comp u, fun y ↦ ?_⟩
      obtain ⟨x, rfl⟩ := ha y
      obtain ⟨z, hz⟩ := hu ⟨c x, x, rfl⟩
      exact ⟨z, congrArg (fun w : c.range ↦ (w : Q × ElemTwo (2 * g)).1) hz⟩
  exact ⟨e.symm⟩

end SectionConjecture.Standard.GeometricPi1
