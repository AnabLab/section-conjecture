import OAI.AlgebraicGeometry.NumericalDimension.SmoothParameters

/-!
# Normality of flat algebras over a discrete valuation ring

test
-/

noncomputable section

namespace SectionConjecture.NormalOverDVR

open IsLocalRing Polynomial
open scoped nonZeroDivisors TensorProduct

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {B : Type*} [CommRing B] [Algebra R B]

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem algebraMapSubmonoid_le_nonZeroDivisors [Module.Flat R B] :
    Algebra.algebraMapSubmonoid B R⁰ ≤ B⁰ := by
  rintro _ ⟨r, hr, rfl⟩
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) hr
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ h ?_
  show r • x = r • 0
  rw [smul_zero, Algebra.smul_def, mul_comm, hx]

theorem mem_span_of_isIntegral_of_mul_eq {S : Type*} [CommRing S] [Algebra B S] {g b : B}
    (hinj : Function.Injective (algebraMap B S))
    (hred : IsReduced (B ⧸ Ideal.span {g})) {x : S} (hx : IsIntegral B x)
    (hxb : algebraMap B S g * x = algebraMap B S b) : b ∈ Ideal.span {g} := by
  obtain ⟨p, hp, hpx⟩ := hx
  have h0 : aeval (algebraMap B S b) (p.scaleRoots g) = 0 := by
    rw [← hxb]; exact scaleRoots_aeval_eq_zero hpx
  have h1 : eval b (p.scaleRoots g) = 0 := by
    apply hinj
    rw [map_zero, ← h0, aeval_algebraMap_apply, aeval_def, Algebra.algebraMap_self, eval₂_id]
  have hmap : (p.scaleRoots g).map (Ideal.Quotient.mk (Ideal.span {g})) = X ^ p.natDegree := by
    ext i
    rw [coeff_map, coeff_scaleRoots, coeff_X_pow]
    rcases lt_trichotomy i p.natDegree with h | rfl | h
    · rw [ite_eq_right h.ne, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self g) _
        (Nat.sub_pos_of_lt h))
    · rw [ite_eq_left rfl, ← leadingCoeff, hp.leadingCoeff, one_mul, Nat.sub_self, pow_zero, map_one]
    · rw [ite_eq_right h.ne', coeff_eq_zero_of_natDegree_lt h, zero_mul, map_zero]
  have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {g}) b) := by
    refine ⟨p.natDegree, ?_⟩
    have := congrArg (Ideal.Quotient.mk (Ideal.span {g})) h1
    rwa [map_zero, ← eval_map_apply, hmap, eval_pow, eval_X] at this
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact hnil.eq_zero

theorem isIntegrallyClosedIn_of_isReduced [Module.Flat R B] (S : Type*) [CommRing S]
    [Algebra B S] [IsLocalization (Algebra.algebraMapSubmonoid B R⁰) S]
    (hred : IsReduced (B ⧸ (maximalIdeal R).map (algebraMap R B))) :
    IsIntegrallyClosedIn B S := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm : (maximalIdeal R).map (algebraMap R B) = Ideal.span {algebraMap R B ϖ} := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
      Set.image_singleton]
  rw [hm] at hred
  set g := algebraMap R B ϖ
  have hinj : Function.Injective (algebraMap B S) :=
    IsLocalization.injective S (algebraMapSubmonoid_le_nonZeroDivisors (R := R))
  have hgu : IsUnit (algebraMap B S g) := IsLocalization.map_units S
    (⟨g, ϖ, mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero, rfl⟩ : Algebra.algebraMapSubmonoid B R⁰)
  have key (x : S) (hx : IsIntegral B x) (b : B) (hxb : algebraMap B S g * x = algebraMap B S b) :
      ∃ c, algebraMap B S c = x := by
    obtain ⟨c, rfl⟩ :=
      Ideal.mem_span_singleton'.mp (mem_span_of_isIntegral_of_mul_eq hinj hred hx hxb)
    refine ⟨c, hgu.mul_left_cancel ?_⟩
    rw [hxb, map_mul, mul_comm]
  have step (n : ℕ) : ∀ x : S, IsIntegral B x → ∀ b : B,
      algebraMap B S g ^ n * x = algebraMap B S b → ∃ c, algebraMap B S c = x := by
    induction n with
    | zero => intro x _ b hxb; exact ⟨b, by rw [← hxb, pow_zero, one_mul]⟩
    | succ n ih =>
      intro x hx b hxb
      obtain ⟨c, hc⟩ := key (algebraMap B S g ^ n * x) ((isIntegral_algebraMap.pow n).mul hx) b
        (by rw [← hxb, pow_succ]; ring)
      exact ih x hx c hc.symm
  refine isIntegrallyClosedIn_iff.mpr ⟨hinj, fun {x} hx ↦ ?_⟩
  obtain ⟨⟨b, ⟨_, r, hr, rfl⟩⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Algebra.algebraMapSubmonoid B R⁰) x
  obtain ⟨n, u, rfl⟩ :=
    IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hr) hϖ
  refine step n _ hx (algebraMap R B ↑u⁻¹ * b) ?_
  have hu : algebraMap R B ↑u⁻¹ * algebraMap R B ↑u = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [← map_pow, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul,
    ← map_mul]
  congr 1
  simp only [g, map_mul, map_pow]
  linear_combination (-b * algebraMap R B ϖ ^ n) * hu

theorem isDomain_isIntegrallyClosed_of_isLocalization [Module.Flat R B] (S : Type*)
    [CommRing S] [Algebra B S] [IsLocalization (Algebra.algebraMapSubmonoid B R⁰) S]
    [IsDomain S] [IsIntegrallyClosed S]
    (hred : IsReduced (B ⧸ (maximalIdeal R).map (algebraMap R B))) :
    IsDomain B ∧ IsIntegrallyClosed B := by
  have := isIntegrallyClosedIn_of_isReduced S hred
  have hinj : Function.Injective (algebraMap B S) :=
    IsLocalization.injective S (algebraMapSubmonoid_le_nonZeroDivisors (R := R))
  have : FaithfulSMul B S := (faithfulSMul_iff_algebraMap_injective B S).mpr hinj
  exact ⟨hinj.isDomain _, IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn B S⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem injective_algebraMap_tensor [Module.Flat R B] (L : Type*) [Field L] [Algebra R L]
    [IsFractionRing R L] : Function.Injective (algebraMap B (B ⊗[R] L)) :=
  IsLocalization.injective (B ⊗[R] L) (algebraMapSubmonoid_le_nonZeroDivisors (R := R))

theorem isDomain_isIntegrallyClosed [Module.Flat R B] (L : Type*) [Field L] [Algebra R L]
    [IsFractionRing R L] [IsDomain (B ⊗[R] L)] [IsIntegrallyClosed (B ⊗[R] L)]
    (hred : IsReduced (B ⊗[R] ResidueField R)) : IsDomain B ∧ IsIntegrallyClosed B :=
  have : IsReduced (B ⊗[R] (R ⧸ maximalIdeal R)) := hred
  isDomain_isIntegrallyClosed_of_isLocalization (B ⊗[R] L) <|
    isReduced_of_injective (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B
      (maximalIdeal R)).toRingHom (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B
      (maximalIdeal R)).injective

section Scheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

theorem exists_isOpenImmersion_pullback {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) (B T : Type u) [CommRing B] [CommRing T] [Algebra R B] [Algebra R T]
    (ι : Spec (.of B) ⟶ Y) [IsOpenImmersion ι]
    (hι : ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    ∃ (j : Spec (.of (B ⊗[R] T)) ⟶ pullback f (Spec.map (CommRingCat.ofHom (algebraMap R T))))
      (k : Spec (.of (B ⊗[R] T)) ⟶ Spec (.of B)), IsOpenImmersion j ∧
      j ≫ pullback.fst _ _ = k ≫ ι := by
  refine ⟨(pullbackSpecIso R B T).inv ≫ (pullback.congrHom hι.symm rfl).hom ≫
    (pullbackRightPullbackFstIso f _ ι).inv ≫ pullback.snd ι (pullback.fst f _),
    (pullbackSpecIso R B T).inv ≫ (pullback.congrHom hι.symm rfl).hom ≫
    (pullbackRightPullbackFstIso f _ ι).inv ≫ pullback.fst ι (pullback.fst f _),
    inferInstance, ?_⟩
  simp only [Category.assoc, pullback.condition]

theorem isDomain_isIntegrallyClosed_of_chart {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (L : Type u) [Field L] [Algebra R L] [IsFractionRing R L]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R)) [Flat f]
    (hgen : IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L)))))
    (hnormal : ∀ x, IsIntegrallyClosed
      ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L)))).presheaf.stalk x))
    (hred : IsReduced (pullback f (Spec.map (CommRingCat.ofHom (residue R)))))
    (B : Type u) [CommRing B] [Algebra R B] [Nontrivial B] (ι : Spec (.of B) ⟶ Y)
    [IsOpenImmersion ι] (hι : ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    IsDomain B ∧ IsIntegrallyClosed B ∧ ∃ y, y ∈ Set.range ι ∧
      y ∈ Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R L)))) := by
  have hred' : IsReduced (pullback f
      (Spec.map (CommRingCat.ofHom (algebraMap R (ResidueField R))))) := hred
  have : Module.Flat R B := by
    have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R B))) := hι ▸ inferInstance
    exact RingHom.flat_algebraMap_iff.mp (HasRingHomProperty.Spec_iff (P := @Flat).mp this)
  have hinj := injective_algebraMap_tensor (R := R) (B := B) L
  have : Nontrivial (B ⊗[R] L) := hinj.nontrivial
  obtain ⟨jL, kL, hjL, hkL⟩ := exists_isOpenImmersion_pullback f B L ι hι
  obtain ⟨jκ, -, hjκ, -⟩ := exists_isOpenImmersion_pullback f B (ResidueField R) ι hι
  obtain ⟨x⟩ : Nonempty (Spec (.of (B ⊗[R] L))) := inferInstance
  have : IsIntegral (Spec (.of (B ⊗[R] L))) := isIntegral_of_isOpenImmersion jL
  have : IsDomain (B ⊗[R] L) := (affine_isIntegral_iff _).mp this
  have : IsIntegrallyClosed (B ⊗[R] L) := by
    have hst (z : Spec (.of (B ⊗[R] L))) :
        IsIntegrallyClosed ((Spec (.of (B ⊗[R] L))).presheaf.stalk z) :=
      have := hnormal (jL z)
      IsIntegrallyClosed.of_equiv (asIso (jL.stalkMap z)).commRingCatIsoToRingEquiv
    have : Nonempty (⊤ : (Spec (.of (B ⊗[R] L))).Opens) := ⟨⟨x, trivial⟩⟩
    have := OAI.NumericalDimensionOne.integrallyClosed_affine_of_stalks hst (isAffineOpen_top _)
    exact IsIntegrallyClosed.of_equiv
      (Scheme.ΓSpecIso (.of (B ⊗[R] L))).commRingCatIsoToRingEquiv
  have : IsReduced (Spec (.of (B ⊗[R] ResidueField R))) := isReduced_of_isOpenImmersion jκ
  have : _root_.IsReduced (B ⊗[R] ResidueField R) := (affine_isReduced_iff _).mp this
  obtain ⟨h1, h2⟩ := isDomain_isIntegrallyClosed (R := R) (B := B) L this
  refine ⟨h1, h2, pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R L))) (jL x),
    ⟨kL x, ?_⟩, ⟨jL x, rfl⟩⟩
  rw [← Scheme.Hom.comp_apply, ← hkL, Scheme.Hom.comp_apply]

end Scheme

end SectionConjecture.NormalOverDVR
