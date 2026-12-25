import OAI.AlgebraicGeometry.NumericalDimension.SmoothParameters

/-!
# Normality over a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `L` and residue field `κ`. This file shows
that a flat `R`-scheme `Y` whose generic fibre `Y ×_R L` is integral and normal and whose special
fibre `Y ×_R κ` is reduced is integral and normal (`isIntegral_and_isIntegrallyClosed_stalk`).
This proves `isIntegral_stalkwiseNormal_of_flat_of_isReduced` in
`SectionConjecture.Standard.NormalModelBaseChange`.

The algebraic part (`isDomain_isIntegrallyClosed`) is the minimal-denominator argument: for a flat
`R`-algebra `B` with `B ⊗_R L` an integrally closed domain and `B ⊗_R κ` reduced, an element of
`B ⊗_R L = B[1/ϖ]` integral over `B` is `b/ϖⁿ`; if `n ≥ 1`, the equation of integral dependence of
`b/ϖ` gives `bᵏ ∈ ϖB`, hence `b ∈ ϖB` and `n` can be lowered. The scheme part applies this to the
rings of sections of the affine opens of `Y`, and gets irreducibility of `Y` from the density of
the generic fibre.
-/

noncomputable section

namespace SectionConjecture.NormalOverDVR

open IsLocalRing Polynomial
open scoped nonZeroDivisors TensorProduct

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {B : Type*} [CommRing B] [Algebra R B]

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The images of the nonzerodivisors of `R` are nonzerodivisors of a flat `R`-algebra. -/
theorem algebraMapSubmonoid_le_nonZeroDivisors [Module.Flat R B] :
    Algebra.algebraMapSubmonoid B R⁰ ≤ B⁰ := by
  rintro _ ⟨r, hr, rfl⟩
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := B) hr
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ h ?_
  show r • x = r • 0
  rw [smul_zero, Algebra.smul_def, mul_comm, hx]

/-- If `x` is integral over `B` and `g x = b` for some `b : B`, and `B/gB` is reduced, then
`b ∈ gB`: the equation of integral dependence of `x`, scaled by powers of `g`, gives `bᵏ ∈ gB`. -/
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
    · rw [ite_eq_left rfl, ← leadingCoeff, hp.leadingCoeff, one_mul, Nat.sub_self, pow_zero,
        map_one]
    · rw [ite_eq_right h.ne', coeff_eq_zero_of_natDegree_lt h, zero_mul, map_zero]
  have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {g}) b) := by
    refine ⟨p.natDegree, ?_⟩
    have := congrArg (Ideal.Quotient.mk (Ideal.span {g})) h1
    rwa [map_zero, ← eval_map_apply, hmap, eval_pow, eval_X] at this
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact hnil.eq_zero

/-- Let `B` be a flat algebra over a discrete valuation ring `R` such that `B ⊗_R κ(R)` is reduced
(as `B ⧸ 𝔪B`). Then `B` is integrally closed in its localization `S` at the nonzero elements of
`R`: an element `b/ϖⁿ` of `S` integral over `B` lies in `B`, by induction on `n`. -/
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

/-- A flat algebra `B` over a discrete valuation ring `R` is an integrally closed domain if its
localization at the nonzero elements of `R` is one and `B ⧸ 𝔪B` is reduced. -/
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
/-- A flat algebra `B` over `R` embeds into `B ⊗_R L`, `L` the fraction field of `R`. -/
theorem injective_algebraMap_tensor [Module.Flat R B] (L : Type*) [Field L] [Algebra R L]
    [IsFractionRing R L] : Function.Injective (algebraMap B (B ⊗[R] L)) :=
  IsLocalization.injective (B ⊗[R] L) (algebraMapSubmonoid_le_nonZeroDivisors (R := R))

/-- Let `R` be a discrete valuation ring with fraction field `L` and `B` a flat `R`-algebra. If
`B ⊗_R L` is an integrally closed domain and `B ⊗_R κ(R)` is reduced, then `B` is an integrally
closed domain. -/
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

/-- If `Spec B → Y` is an open immersion over `Spec R`, then for every `R`-algebra `T` the scheme
`Spec (B ⊗_R T)` is an open subscheme of `Y ×_R T`, compatibly with the projections to `Y`. -/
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

/-- Let `Y → Spec R` be flat over a discrete valuation ring `R`, with integral and normal generic
fibre and reduced special fibre, and let `Spec B → Y` be an open immersion over `Spec R`, `B ≠ 0`.
Then `B` is an integrally closed domain, and the image of `Spec B` meets the generic fibre. -/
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

/-- Let `R` be a discrete valuation ring with fraction field `L` and residue field `κ`, and
`Y → Spec R` a flat morphism. If the generic fibre `Y ×_R L` is integral with integrally closed
local rings and the special fibre `Y ×_R κ` is reduced, then `Y` is integral and its local rings
are integrally closed.

Proof. The ring of sections of every nonempty affine open of `Y` is an integrally closed domain
(`isDomain_isIntegrallyClosed_of_chart`), hence so are the local rings. Every nonempty affine open
meets the generic fibre, which is irreducible; so the generic fibre is dense and `Y` is
irreducible. -/
theorem isIntegral_and_isIntegrallyClosed_stalk {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (L : Type u) [Field L] [Algebra R L] [IsFractionRing R L]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R)) [Flat f]
    (hgen : IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L)))))
    (hnormal : ∀ x, IsIntegrallyClosed
      ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap R L)))).presheaf.stalk x))
    (hred : IsReduced (pullback f (Spec.map (CommRingCat.ofHom (residue R))))) :
    IsIntegral Y ∧ ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y) := by
  have key (V : Y.Opens) (hV : IsAffineOpen V) (y : Y) (hy : y ∈ V) :
      IsDomain Γ(Y, V) ∧ IsIntegrallyClosed Γ(Y, V) ∧ ∃ z ∈ V,
        z ∈ Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R L)))) := by
    let : Algebra R Γ(Y, V) := (Spec.preimage (hV.fromSpec ≫ f)).hom.toAlgebra
    have : Nontrivial Γ(Y, V) := (Y.presheaf.germ V y hy).hom.domain_nontrivial
    obtain ⟨h1, h2, z, ⟨w, rfl⟩, hz⟩ := isDomain_isIntegrallyClosed_of_chart L f hgen hnormal
      hred Γ(Y, V) hV.fromSpec (Spec.map_preimage _).symm
    exact ⟨h1, h2, _, hV.range_fromSpec.le ⟨w, rfl⟩, hz⟩
  have hstalk (y : Y) :
      IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y) := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    obtain ⟨h1, h2, -⟩ := key V hV y hyV
    let := Y.presheaf.algebra_section_stalk ⟨y, hyV⟩
    have := hV.isLocalization_stalk ⟨y, hyV⟩
    have hle := le_nonZeroDivisors_of_noZeroDivisors (fun h ↦ h (zero_mem _) :
      (0 : Γ(Y, V)) ∉ (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl)
    exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors _ hle,
      isIntegrallyClosed_of_isLocalization _ _ hle⟩
  have : ∀ y : Y, _root_.IsReduced (Y.presheaf.stalk y) := fun y ↦
    have := (hstalk y).1
    inferInstance
  have : IsReduced Y := isReduced_of_isReduced_stalk Y
  have : IrreducibleSpace Y := by
    have hU : IsIrreducible
        (Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R L))))) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image _
        (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R L)))).continuous.continuousOn
    have hd : Dense
        (Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R L))))) := by
      refine dense_iff_inter_open.mpr fun W hW ⟨y, hy⟩ ↦ ?_
      obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ :=
        Y.isBasis_affineOpens.exists_subset_of_mem_open hy hW
      obtain ⟨-, -, z, hzV, hzU⟩ := key V hV y hyV
      exact ⟨z, hVW hzV, hzU⟩
    rw [irreducibleSpace_def, Set.top_eq_univ, ← hd.closure_eq]
    exact hU.closure
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced Y, fun y ↦ (hstalk y).2⟩

end Scheme

end SectionConjecture.NormalOverDVR
