import SectionConjecture.Phase2.Patching.Exterior
import SectionConjecture.Phase2.Patching.Gluing
import SectionConjecture.Phase2.Patching.Decomposition
import SectionConjecture.Phase2.Patching.Unramified
import SectionConjecture.Phase2.CollarTransfer
import SectionConjecture.Standard.EtaleCoverDescent
import SectionConjecture.Ported.WeilCurves.FunctionField.ZerosPoles
import SectionConjecture.PartI.Horizontal

/-!
# The patched cover

The gluing argument of §3 (`prop:patching`) and §4 (`prop:first-stage`) of *The p-adic section
conjecture*, for the function fields `X ⊆ D, E` of curves over an algebraically closed field `K`
that is dense in a complete field `C`. Glue the pullback of `E / X` over the exterior of small
disks to trivial covers of the disks, algebraize over `C` and descend to `K`.
-/

namespace SectionConjecture.Phase2

open Standard
open scoped TensorProduct

/-- Some point of the analytic curve of `M` satisfies `|h| ≤ 1`: a zero of `h`. -/
theorem exists_isBerkovichPoint {C M : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
    [IsAlgClosed C] [CharZero C] [Field M] [Algebra C M] (hM : IsCurveFunctionField C M) {h : M}
    (hh : Transcendental C h) :
    ∃ φ : MulRingSeminorm (regularRing C {h}), IsBerkovichPoint C φ ∧
      φ (regularRing.of (Set.mem_singleton h)) ≤ 1 := by
  have := hM.isFunctionField
  obtain ⟨P, hP⟩ := WeilCurves.FunctionField.Place.exists_ord_pos hh
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hh isAlgebraic_zero
  have hhP : h ∈ P.1.nonunits := (P.ord_pos_iff.mp hP).2
  have hle : ∀ x ∈ regularRing C {h}, x ∈ P.1 := fun x hx ↦
    (mem_regularRing_iff _ x).mp hx P (by
      rintro _ rfl
      exact P.1.nonunits_le hhP)
  let e : C ≃+* P.ResidueField := RingEquiv.ofBijective (algebraMap C P.ResidueField)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let i : regularRing C {h} →+* P.1 :=
    (regularRing C {h}).val.toRingHom.codRestrict P.1.toSubring fun x ↦ hle x x.2
  let r : regularRing C {h} →+* C := e.symm.toRingHom.comp (P.residue.comp i)
  let ν : MulRingSeminorm C :=
    { toFun := norm
      map_zero' := norm_zero
      map_one' := norm_one
      map_mul' := norm_mul
      add_le' := norm_add_le
      neg' := norm_neg }
  refine ⟨comapSeminorm ν r, ⟨fun x y ↦ ?_, fun c ↦ ?_⟩, ?_⟩
  · rw [comapSeminorm_apply, map_add]
    exact IsUltrametricDist.norm_add_le_max (r x) (r y)
  · have h1 : r (algebraMap C _ c) = c := (RingEquiv.symm_apply_eq e).mpr rfl
    exact congrArg norm h1
  · have h0 : r (regularRing.of (Set.mem_singleton h)) = 0 := by
      refine (RingEquiv.symm_apply_eq e).mpr ?_
      rw [map_zero]
      exact P.residue_eq_zero_iff.mpr
        ((ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hhP).choose_spec)
    rw [comapSeminorm_apply, h0, map_zero]
    exact zero_le_one

/-- A nonconstant function stays nonconstant after extension of the constants. -/
theorem transcendental_tmul {K C D : Type} [Field K] [Field C] [Algebra K C] [CommRing D]
    [Algebra K D] {x : D} (hx : Transcendental K x) :
    Transcendental C ((1 : C) ⊗ₜ[K] x) := by
  rw [transcendental_iff_injective] at hx ⊢
  have h1 : Function.Injective
      (Algebra.TensorProduct.map (AlgHom.id C C) (Polynomial.aeval (R := K) x)) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := C)
      (Polynomial.aeval (R := K) x).toLinearMap hx
  have h2 : (Polynomial.aeval ((1 : C) ⊗ₜ[K] x)) =
      (Algebra.TensorProduct.map (AlgHom.id C C) (Polynomial.aeval (R := K) x)).comp
        (polyEquivTensor' K C).toAlgHom := by
    ext
    simp [polyEquivTensor']
  rw [h2]
  exact h1.comp (polyEquivTensor' K C).injective

section Main

open _root_.ValuationSubring

variable {K C X D E : Type} [Field K] [IsAlgClosed K] [CharZero K]
  [NontriviallyNormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]
  [CharZero C] [Algebra K C]
  [Field X] [Algebra K X] [WeilCurves.FunctionField.IsFunctionField K X]
  [Field D] [Algebra K D] [Algebra X D] [IsScalarTower K X D]
  [Field E] [Algebra K E] [Algebra X E] [IsScalarTower K X E]
  [WeilCurves.FunctionField.IsFunctionField K E]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- **The patched cover.** It is a finite étale cover of the curve of `D`. At each point outside
the disks the functions on the cover `E / X` can be evaluated, compatibly with the functions on
`X`. -/
theorem exists_patched_cover (hD : IsCurveFunctionField K D)
    (hdense : DenseRange (algebraMap K C)) {β : Type} [Fintype β] [Nonempty β]
    {P : β → WeilCurves.FunctionField.Place K X} (hP : Function.Injective P)
    {τ υ : β → X} {ϖ : K} {π : β → K} {x : β → X}
    (hx : IsDiskSystem K C P τ υ ϖ π x) (hϖ0 : ϖ ≠ 0) (hϖ : ‖algebraMap K C ϖ‖ < 1)
    (hτ : ∀ Q, (τ Q)⁻¹ ∉ (P Q).1) (hυ : ∀ Q, υ Q ∈ regularRing K {τ Q, (τ Q)⁻¹})
    (hsplit : ∀ Q, SplitsOnCircle K C D E (regularRing.of (Set.mem_insert (τ Q) {(τ Q)⁻¹}))
      ⟨υ Q, hυ Q⟩ (π Q) ϖ)
    {h : X} (hh : h = ∑ Q, x Q) [FiniteDimensional X E] [IsGalois X E]
    (hfix : ∀ V : ValuationSubring E, (∀ c : K, algebraMap X E (algebraMap K X c) ∈ V) →
      algebraMap X E h ∈ V → V ≠ ⊤ → ∀ σ : Gal(E / X), (∀ x : E, σ x ∈ V ↔ x ∈ V) →
        (∀ x : V, V.valuation (σ x.val - x.val) < 1) → σ = 1) :
    ∃ (N : Type) (_ : CommRing N) (_ : Algebra D N), IsEtaleCurveCover K D N ∧ Nontrivial N ∧
      ∀ (H Γ : Type) [Field H] [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ] [Valued H Γ]
        [CompleteSpace H] (j : N →+* H),
        (∀ (c : K) (n : ℤ), (Valued.v (j (algebraMap D N (algebraMap K D c))) : Γ) ≤
          Valued.v (j (algebraMap D N (algebraMap K D ϖ))) ^ n ↔
            ‖algebraMap K C c‖ ≤ ‖algebraMap K C ϖ‖ ^ n) →
        (Valued.v (j (algebraMap D N (algebraMap X D h))) : Γ) ≤ 1 →
        letI := (j.comp ((algebraMap D N).comp (algebraMap X D))).toAlgebra
        HasAffineEvaluation X E H := by
  have := hD.isFunctionField
  -- The curve over `C`.
  have := ConstantExtension.tensor_domain C hD
  let M := FractionRing (C ⊗[K] D)
  let : Algebra X M := ((algebraMap D M).comp (algebraMap X D)).toAlgebra
  have : IsScalarTower X D M := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K C M := inferInstance
  have : IsScalarTower K D M := inferInstance
  have : IsScalarTower K X M := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply X D M, ← IsScalarTower.algebraMap_apply K X D,
      ← IsScalarTower.algebraMap_apply K D M]
  have hM : IsCurveFunctionField C M := ConstantExtension.curve hD M
  -- `h` is not constant.
  have hhK : Transcendental K h := fun hal ↦ by
    obtain ⟨Q⟩ : Nonempty β := inferInstance
    obtain ⟨c, rfl⟩ : h ∈ (algebraMap K X).range := 
      IntermediateField.mem_bot.mp (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
        (algebraicClosure K X) ▸ mem_algebraicClosure_iff.mpr hal)
    exact (hx.sum_mem_iff hP (P Q)).mp (hh ▸ (P Q).algebraMap_mem c) ⟨Q, rfl⟩
  have hhD : Transcendental K (algebraMap X D h) :=
    (transcendental_algebraMap_iff (algebraMap X D).injective).mpr hhK
  have hhM : Transcendental C (algebraMap X M h) :=
    (transcendental_algebraMap_iff (IsFractionRing.injective (C ⊗[K] D) M)).mpr
      (transcendental_tmul hhD)
  -- The exterior cover is finite étale.
  obtain ⟨hf1, hf2⟩ := finite_etale_of_inertia_trivial hhK hfix
  -- Glue and descend.
  obtain ⟨A₀, _, _, _, _, hA₀, hKA, N', _, _, hN', ⟨e₀⟩⟩ :=
    exists_etaleCurveCover_of_disks hP hx hϖ hτ hυ hsplit hM hh hhM
  have hgen : IntermediateField.adjoin C (Set.range (algebraMap D M)) = ⊤ := by
    refine eq_top_iff.mpr fun z _ ↦ ?_
    have hm (r : C ⊗[K] D) : algebraMap (C ⊗[K] D) M r ∈
        IntermediateField.adjoin C (Set.range (algebraMap D M)) := by
      induction r using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
      | tmul a b =>
        have h1 : algebraMap (C ⊗[K] D) M (a ⊗ₜ b) = algebraMap C M a * algebraMap D M b := by
          rw [IsScalarTower.algebraMap_apply C (C ⊗[K] D) M,
            IsScalarTower.algebraMap_apply D (C ⊗[K] D) M, ← map_mul]
          refine congrArg _ (Eq.trans ?_ (Algebra.TensorProduct.tmul_mul_tmul a 1 1 b).symm)
          rw [mul_one, one_mul]
        rw [h1]
        exact mul_mem (IntermediateField.algebraMap_mem _ a)
          (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (C ⊗[K] D) z
    exact div_mem (hm a) (hm b)
  obtain ⟨N, _, _, hN, ⟨e⟩⟩ := exists_descent_etaleCurveCover K C D M N' hD hM hgen hN'
  have := hN.etale
  have : IsDedekindDomain (regularRing K {h}) :=
    have : Fact (Transcendental K h) := ⟨hhK⟩
    inferInstanceAs (IsDedekindDomain (WeilCurves.FunctionField.chartRing K h))
  have : IsFractionRing (regularRing K {h}) X :=
    have : Fact (Transcendental K h) := ⟨hhK⟩
    inferInstanceAs (IsFractionRing (WeilCurves.FunctionField.chartRing K h) X)
  have hinj : Function.Injective
      (algebraMap (regularRing K {h}) (integralClosure (regularRing K {h}) E)) := fun a b hab ↦
    Subtype.ext ((algebraMap X E).injective (congrArg Subtype.val hab))
  refine ⟨N, inferInstance, inferInstance, hN, ?_, fun H Γ _ _ _ _ _ j hj hjh ↦ ?_⟩
  · by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h1 : Subsingleton N' :=
      have : Subsingleton (M ⊗[D] N) := inferInstance
      e.symm.toEquiv.subsingleton
    have h2 : Subsingleton (A₀ ⊗[regularRing K {h}] integralClosure (regularRing K {h}) E) :=
      have : Subsingleton (integralClosure (regularRing C {algebraMap X M h}) N') := inferInstance
      have : Subsingleton (A₀ ⊗[regularRing C {algebraMap X M h}]
        integralClosure (regularRing C {algebraMap X M h}) N') := inferInstance
      e₀.symm.toEquiv.subsingleton
    have : Nontrivial A₀ := by
      obtain ⟨φ, hφ⟩ := exists_isBerkovichPoint hM hhM
      refine ⟨1, 0, fun h10 ↦ ?_⟩
      have h3 := hA₀.le_norm hφ 1
      rw [map_one, map_one, h10, norm_zero] at h3
      exact h3.not_gt one_pos
    have := nontrivial_baseChange hinj A₀
    exact not_subsingleton _ h2
  · obtain ⟨f, hf⟩ := exists_exterior_evaluation hD e hdense hϖ0 hϖ j hj hjh hA₀ hKA e₀
    exact ⟨regularRing K {h}, integralClosure (regularRing K {h}) E, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      IsIntegralClosure.isFractionRing_of_finite_extension (regularRing K {h}) X E _, inferInstance,
      inferInstance, inferInstance, inferInstance, f, hf⟩

end Main

end SectionConjecture.Phase2
