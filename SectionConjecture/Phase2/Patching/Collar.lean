import SectionConjecture.Phase2.SpectralCollar
import SectionConjecture.Phase2.Patching.Circle
import SectionConjecture.Phase2.Patching.Geometric

/-!
# From closed collars to circles

The functions of `collarRing D t` are the functions on the curve of `D` that are regular over the
punctured line of `t`. So a cover that splits over a closed collar splits over each circle in the
collar, in the sense of `SplitsOnCircle`. Used for §3 (`prop:patching`) of *The p-adic section
conjecture*.
-/

namespace SectionConjecture.Phase2

open Standard
open scoped TensorProduct

section Transport

variable {R R' S S' A : Type} [CommRing R] [CommRing R'] [CommRing S] [CommRing S'] [CommRing A]
  [Algebra R S] [Algebra R' S'] [Algebra R A] [Algebra R' A]

private theorem exists_tensor_map (e : R →+* R') (g : S →+* S')
    (h1 : ∀ r, g (algebraMap R S r) = algebraMap R' S' (e r))
    (h2 : ∀ r, algebraMap R A r = algebraMap R' A (e r)) :
    ∃ G : A ⊗[R] S →ₐ[A] A ⊗[R'] S', ∀ s, G (1 ⊗ₜ s) = 1 ⊗ₜ g s := by
  have h3 (r : R) : algebraMap R (A ⊗[R'] S') r = algebraMap A _ (algebraMap R A r) := rfl
  let g' : S →ₐ[R] A ⊗[R'] S' :=
    { (Algebra.TensorProduct.includeRight (R := R') (A := A)).toRingHom.comp g with
      commutes' := fun r ↦ by
        change (1 : A) ⊗ₜ[R'] g (algebraMap R S r) = _
        rw [h1, h3, h2, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, Algebra.TensorProduct.tmul_one_eq_one_tmul] }
  refine ⟨Algebra.TensorProduct.lift (Algebra.ofId A _) g' fun _ _ ↦ Commute.all _ _, fun s ↦ ?_⟩
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

/-- A base change does not see an isomorphism of the base. -/
theorem nonempty_tensor_equiv (e : R ≃+* R') (g : S ≃+* S')
    (h1 : ∀ r, g (algebraMap R S r) = algebraMap R' S' (e r))
    (h2 : ∀ r, algebraMap R A r = algebraMap R' A (e r)) :
    Nonempty (A ⊗[R] S ≃ₐ[A] A ⊗[R'] S') := by
  obtain ⟨G, hG⟩ := exists_tensor_map (A := A) (e : R →+* R') (g : S →+* S') h1 h2
  obtain ⟨G', hG'⟩ := exists_tensor_map (A := A) (e.symm : R' →+* R) (g.symm : S' →+* S)
    (fun r ↦ by
      change g.symm _ = algebraMap R S (e.symm r)
      rw [RingEquiv.symm_apply_eq, h1, e.apply_symm_apply])
    fun r ↦ by
      change _ = algebraMap R A (e.symm r)
      rw [h2, e.apply_symm_apply]
  refine ⟨AlgEquiv.ofAlgHom G G' (Algebra.TensorProduct.ext' fun a s ↦ ?_)
    (Algebra.TensorProduct.ext' fun a s ↦ ?_)⟩
  · have h : a ⊗ₜ[R'] s = a • ((1 : A) ⊗ₜ[R'] s) := by rw [TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
    rw [h, map_smul, AlgHom.comp_apply, hG', hG]
    exact congrArg (a • (1 : A) ⊗ₜ[R'] ·) (g.apply_symm_apply s)
  · have h : a ⊗ₜ[R] s = a • ((1 : A) ⊗ₜ[R] s) := by rw [TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
    rw [h, map_smul, AlgHom.comp_apply, hG, hG']
    exact congrArg (a • (1 : A) ⊗ₜ[R] ·) (g.symm_apply_apply s)

/-- Splitting over a circle can be tested on isomorphic copies of the rings of functions. -/
theorem splitsOnCircle_of_equiv {K C X D E : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [NormedField C] [Algebra K C]
    [Field X] [Algebra K X] [WeilCurves.FunctionField.IsFunctionField K X]
    [Field D] [Algebra K D] [Algebra X D] [IsScalarTower K X D]
    [WeilCurves.FunctionField.IsFunctionField K D]
    [Field E] [Algebra K E] [Algebra X E] [IsScalarTower K X E]
    [WeilCurves.FunctionField.IsFunctionField K E]
    {s : Set X} (t u : regularRing K s) (π ϖ : K) {R S T : Type} [CommRing R] [CommRing S]
    [CommRing T] (i : R →+* S) (j : R →+* T) (e₀ : R ≃+* regularRing K s)
    (eD : S ≃+* integralClosure (regularRing K s) D)
    (eE : T ≃+* integralClosure (regularRing K s) E)
    (hD : ∀ x, ((eD (i x) : integralClosure (regularRing K s) D) : D) = algebraMap X D (e₀ x))
    (hE : ∀ x, ((eE (j x) : integralClosure (regularRing K s) E) : E) = algebraMap X E (e₀ x))
    (h : ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : S →+* A),
      (∀ (x : S) (n : ℕ), (∀ φ : MulRingSeminorm S, IsNonarchimedean φ →
        (∀ z c, ((eD z : integralClosure (regularRing K s) D) : D) =
          algebraMap X D (algebraMap K X c) → φ z = ‖algebraMap K C c‖) →
        (∀ z, ((eD z : integralClosure (regularRing K s) D) : D) = algebraMap X D t →
          φ z = ‖algebraMap K C π‖) →
        (∀ z, ((eD z : integralClosure (regularRing K s) D) : D) = algebraMap X D u →
          φ z ≤ ‖algebraMap K C ϖ‖) → φ x ≤ ‖algebraMap K C ϖ‖ ^ n) →
        ‖f x‖ ≤ ‖algebraMap K C ϖ‖ ^ n) →
      ∃ ι : Type, Finite ι ∧
        letI := (f.comp i).toAlgebra
        letI := j.toAlgebra
        Nonempty (A ⊗[R] T ≃ₐ[A] (ι → A))) :
    SplitsOnCircle K C D E t u π ϖ := by
  intro A _ _ f hf
  obtain ⟨ι, hι, ⟨e⟩⟩ := h A (f.comp eD.toRingHom) fun x n hx ↦ by
    refine hf (eD x) n fun φ hφ ↦ ?_
    refine hx (comapSeminorm φ eD.toRingHom) (fun x y ↦ ?_) (fun z c hz ↦ ?_) (fun z hz ↦ ?_)
      fun z hz ↦ ?_
    · rw [comapSeminorm_apply, map_add]
      exact hφ.nonarchimedean _ _
    · have h1 : eD z = algebraMap _ _ (algebraMap K (regularRing K s) c) := Subtype.ext hz
      exact (congrArg φ h1).trans (hφ.constants c)
    · have h1 : eD z = algebraMap _ _ t := Subtype.ext hz
      exact (congrArg φ h1).trans hφ.radius
    · have h1 : eD z = algebraMap _ _ u := Subtype.ext hz
      exact (congrArg φ h1).trans_le hφ.disk
  refine ⟨ι, hι, ?_⟩
  let := (f.comp (algebraMap (regularRing K s) (integralClosure (regularRing K s) D))).toAlgebra
  let := ((f.comp eD.toRingHom).comp i).toAlgebra
  let := j.toAlgebra
  obtain ⟨e'⟩ := nonempty_tensor_equiv (A := A) e₀ eE (fun x ↦ Subtype.ext (hE x))
    fun x ↦ congrArg f (Subtype.ext (hD x) : eD (i x) = algebraMap _ _ (e₀ x))
  exact ⟨e'.symm.trans e⟩

end Transport

open _root_.ValuationSubring

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

attribute [local instance] constantsAlgebra isScalarTower_constants

/-- The functions regular over the punctured line of `t`, on a curve between `K₀` and `Ω`. -/
theorem mem_regularRing_iff_liesOver [CharZero k] (hF : IsCurveFunctionField k F) {L : Type}
    [Field L] [Algebra (Kbar k F) L] [Algebra L (Ω F)] [IsScalarTower (Kbar k F) L (Ω F)]
    [WeilCurves.FunctionField.IsFunctionField (Kbar k F) L] {t x : L} (ht : t ≠ 0) :
    x ∈ regularRing (Kbar k F) {t, t⁻¹} ↔ ∀ (P : Place k F) (V : ValuationSubring (Ω F)),
      LiesOver k F V P → V.valuation (algebraMap L (Ω F) t) = 1 → algebraMap L (Ω F) x ∈ V := by
  have ht0 : algebraMap L (Ω F) t ≠ 0 := by simpa using ht
  rw [mem_regularRing_iff]
  constructor
  · intro h P V hV h1
    by_cases htop : V.comap (algebraMap L (Ω F)) = ⊤
    · exact (htop ▸ trivial : x ∈ V.comap (algebraMap L (Ω F)))
    refine h ⟨V.comap (algebraMap L (Ω F)), htop, fun c ↦ ?_⟩ ?_
    · change algebraMap L (Ω F) (algebraMap (Kbar k F) L c) ∈ V
      rw [← IsScalarTower.algebraMap_apply]
      exact coe_mem_of_liesOver hV c
    · rintro y (rfl | rfl)
      · exact (V.valuation_le_one_iff _).mp h1.le
      · change algebraMap L (Ω F) _ ∈ V
        rw [map_inv₀, ← V.valuation_le_one_iff, map_inv₀, h1, inv_one]
  · intro h P hP
    obtain ⟨V, hV⟩ := OAI.NumberTheory.Transcendence.RZ.exists_extension
      (algebraMap L (Ω F)) P.1
    have hVP (y : L) : algebraMap L (Ω F) y ∈ V ↔ y ∈ P.1 := by rw [← hV]; rfl
    refine (hVP x).mp ?_
    rcases PartI.forall_mem_or_exists_liesOver hF V fun a ↦ by
      rw [IsScalarTower.algebraMap_apply k (Kbar k F) (Ω F),
        IsScalarTower.algebraMap_apply (Kbar k F) L (Ω F), hVP]
      exact P.algebraMap_mem _ with hall | ⟨Q, hQ⟩
    · exact hall _
    refine h Q V hQ (le_antisymm ?_ ?_)
    · exact (V.valuation_le_one_iff _).mpr ((hVP _).mpr (hP _ (Set.mem_insert _ _)))
    · have h2 := (V.valuation_le_one_iff _).mpr
        ((hVP _).mpr (hP _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      rwa [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).mpr ht0)] at h2

section Bridge

variable [CharZero k]

/-- `collarRing D t` consists of the functions on the curve of `D` regular over the punctured line
of `t`. -/
theorem exists_collarRing_equiv {t : K₀} (hF : IsCurveFunctionField k F) (ht : t ≠ 0)
    (D : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ D] :
    ∃ e : collarRing D t ≃+* integralClosure (regularRing (Kbar k F) {t, t⁻¹}) D,
      ∀ x, (((e x : integralClosure (regularRing (Kbar k F) {t, t⁻¹}) D) : D) : Ω F) = x := by
  have := (isCurveFunctionField_of_finite_adjoin hF D).isFunctionField
  have : IsScalarTower (Kbar k F) D (Ω F) := .of_algebraMap_eq fun _ ↦ rfl
  have hiff (x : D) : x ∈ integralClosure (regularRing (Kbar k F) {t, t⁻¹}) D ↔
      (x : Ω F) ∈ collarRing D t := by
    rw [mem_regularRing_of_isIntegral (K := Kbar k F) (X := K₀) (L := D), Set.image_pair, map_inv₀,
      mem_regularRing_iff_liesOver hF (by simpa using ht)]
    exact ⟨fun h ↦ ⟨x.2, h⟩, fun h ↦ h.2⟩
  exact ⟨{ toFun := fun x ↦ ⟨⟨x, x.2.1⟩, (hiff _).mpr x.2⟩
           invFun := fun x ↦ ⟨((x : D) : Ω F), (hiff _).mp x.2⟩
           left_inv := fun _ ↦ rfl
           right_inv := fun _ ↦ rfl
           map_mul' := fun _ _ ↦ rfl
           map_add' := fun _ _ ↦ rfl }, fun _ ↦ rfl⟩

/-- The functions on the curve of `K₀` regular over the punctured line of `t`. -/
theorem exists_collarRing_bot_equiv {t : K₀} (hF : IsCurveFunctionField k F) (ht : t ≠ 0) :
    ∃ e : collarRing (⊥ : IntermediateField K₀ (Ω F)) t ≃+* regularRing (Kbar k F) {t, t⁻¹},
      ∀ x, ((e x : K₀) : Ω F) = x := by
  have := (isCurveFunctionField_adjoin hF).isFunctionField
  have hiff (x : K₀) : x ∈ regularRing (Kbar k F) {t, t⁻¹} ↔
      (x : Ω F) ∈ collarRing (⊥ : IntermediateField K₀ (Ω F)) t := by
    rw [mem_regularRing_iff_liesOver hF ht]
    exact ⟨fun h ↦ ⟨IntermediateField.algebraMap_mem _ x, h⟩, fun h ↦ h.2⟩
  have hbot (x : collarRing (⊥ : IntermediateField K₀ (Ω F)) t) : (x : Ω F) ∈ K₀ := by
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp x.2.1
    rw [← hy]
    exact y.2
  exact ⟨{ toFun := fun x ↦ ⟨⟨x, hbot x⟩, (hiff _).mpr x.2⟩
           invFun := fun x ↦ ⟨((x : K₀) : Ω F), (hiff _).mp x.2⟩
           left_inv := fun _ ↦ rfl
           right_inv := fun _ ↦ rfl
           map_mul' := fun _ _ ↦ rfl
           map_add' := fun _ _ ↦ rfl }, fun _ ↦ rfl⟩

/-- **From a collar to a circle.** A cover that splits over the part of a closed collar in the disk
`|u| ≤ |p|` splits over each circle in this collar. -/
theorem splitsOnCircle_of_collar {t : K₀} (hF : IsCurveFunctionField k F) (ht : t ≠ 0)
    {C : Type} [NormedField C] [Algebra (Kbar k F) C] {p : ℕ}
    {W : ValuationSubring (Ω F)} (hp : ‖algebraMap (Kbar k F) C p‖ = 1 / (p : ℝ))
    (hW : ∀ (c : Kbar k F) (n : ℤ), ‖algebraMap (Kbar k F) C c‖ ≤ (p : ℝ) ^ n ↔
      W.valuation (c : Ω F) ≤ W.valuation (p : Ω F) ^ (-n))
    (D E : IntermediateField K₀ (Ω F)) [FiniteDimensional K₀ D] [FiniteDimensional K₀ E]
    (u : collarRing (⊥ : IntermediateField K₀ (Ω F)) t) {u' : regularRing (Kbar k F) {t, t⁻¹}}
    (hu : ((u' : K₀) : Ω F) = u) {r a b : ℕ} (hab : a < b) {π : Kbar k F}
    (hπ : ‖algebraMap (Kbar k F) C π‖ ^ r = (1 / (p : ℝ)) ^ a) (hp1 : 1 < p)
    (hle : ∀ D : IntermediateField K₀ (Ω F),
      collarRing (⊥ : IntermediateField K₀ (Ω F)) t ≤ collarRing D t)
    (h : ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : collarRing D t →+* A),
      (∀ (x : collarRing D t) (n : ℕ),
        (∀ φ : MulRingSeminorm (collarRing D t), IsCollarPoint p W D t ht r a b φ →
          φ (Subring.inclusion (hle D) u) ≤ 1 / (p : ℝ) → φ x ≤ (1 / (p : ℝ)) ^ n) →
        ‖f x‖ ≤ (1 / (p : ℝ)) ^ n) →
      ∃ ι : Type, Finite ι ∧
        letI := (f.comp (Subring.inclusion (hle D))).toAlgebra
        letI := (Subring.inclusion (hle E)).toAlgebra
        Nonempty ((A ⊗[collarRing (⊥ : IntermediateField K₀ (Ω F)) t] (collarRing E t)) ≃ₐ[A]
          (ι → A))) :
    SplitsOnCircle (Kbar k F) C D E (regularRing.of (Set.mem_insert t {t⁻¹})) u' π
      (p : Kbar k F) := by
  have : CharZero (Kbar k F) :=
    charZero_of_injective_algebraMap (algebraMap k (Kbar k F)).injective
  have : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  have := (isCurveFunctionField_adjoin hF).isFunctionField
  have := (isCurveFunctionField_of_finite_adjoin hF D).isFunctionField
  have := (isCurveFunctionField_of_finite_adjoin hF E).isFunctionField
  obtain ⟨eD, heD⟩ := exists_collarRing_equiv hF ht D
  obtain ⟨eE, heE⟩ := exists_collarRing_equiv hF ht E
  obtain ⟨e₀, he₀⟩ := exists_collarRing_bot_equiv hF ht
  have hp0 : (0 : ℝ) < 1 / p := by positivity
  refine splitsOnCircle_of_equiv _ _ _ _ (Subring.inclusion (hle D)) (Subring.inclusion (hle E))
    e₀ eD eE (fun x ↦ Subtype.ext ((heD _).trans (he₀ x).symm))
    (fun x ↦ Subtype.ext ((heE _).trans (he₀ x).symm)) fun A _ _ f hf ↦ h A f fun x n hx ↦ ?_
  rw [hp] at hf
  refine hf x n fun φ h1 h2 h3 h4 ↦ hx φ ⟨h1, fun z c hz n ↦ ?_, ?_⟩ ?_
  · rw [h2 z c (Subtype.ext ((heD z).trans hz))]
    exact hW c n
  · rw [h3 _ (Subtype.ext (heD _)), hπ]
    refine ⟨pow_le_pow_of_le_one hp0.le ?_ hab.le, le_rfl⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast hp1.le
  · exact h4 _ (Subtype.ext ((heD _).trans hu.symm))

end Bridge

end SectionConjecture.Phase2
