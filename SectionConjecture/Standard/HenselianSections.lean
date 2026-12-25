import OAI.NumberTheory.Transcendence.Geo.An.SmoothLift
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.Cart
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Sections of a smooth scheme over a henselian discrete valuation ring are dense

Let `R` be a henselian discrete valuation ring with algebraically closed residue field `κ` and `W`
a smooth `R`-scheme.

* `HenselianSections.exists_special`: the points of `W(R)` meet every non-empty open subset of
  the special fibre `W_κ` (Hensel's lemma for smooth schemes, S. Bosch, W. Lütkebohmert,
  M. Raynaud, *Néron Models*, Springer 1990, 2.3/5).
* `HenselianSections.exists_section_mem`: if `W` is integral and has a non-empty special fibre,
  the points of `W(R)` meet every non-empty open subset `O` of `W` at the generic point of
  `Spec R`.
* `HenselianSections.exists_geometric`: if `Ω` is a field extension of the fraction field of `R`
  such that the fibre `W_Ω` is integral, and `W` has a non-empty special fibre, the points of
  `W(R)` meet every non-empty open subset of `W_Ω`.

For the second statement let `U = Spec B` be an affine open of `W` that meets the special fibre,
and `g ≠ 0` a function on `U` whose non-vanishing locus lies in `O`. Every section of `U` along
which `g` is not zero solves the problem. Dividing by a power of a
uniformizer `ϖ`, which is invertible on the generic fibre, we may assume `g ∉ ϖB`. Since `B/ϖB` is
reduced, `g` does not vanish at some `κ`-point of `U`. That point lifts to `U(R)`, and `g` is a unit
along the lift.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open scoped TensorProduct

namespace SectionConjecture.HenselianSections

/-! ### The affine statement -/

section Algebra

/-- A smooth algebra over a field is reduced. -/
theorem isReduced_of_smooth (κ S : Type) [Field κ] [CommRing S] [Algebra κ S]
    [Algebra.Smooth κ S] : _root_.IsReduced S := by
  have hf : Smooth (Sp.map (algebraMap κ S)) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      ((RingHom.smooth_algebraMap (R := κ) (S := S)).mpr inferInstance)
  have : AlgebraicGeometry.IsReduced (Sp S) := @isReduced_of_isReduced_stalk (Sp S) fun x ↦
    have := (Sp.map (algebraMap κ S)).isDomain_os x
    inferInstanceAs (_root_.IsReduced ((Sp S).Os x))
  exact (affine_isReduced_iff (.of S)).mp this

/-- A nonzero function on a reduced affine scheme of finite type over an algebraically closed
field is nonzero at some rational point. -/
theorem exists_algHom_ne_zero_of_isReduced (κ S : Type) [Field κ] [IsAlgClosed κ] [CommRing S]
    [Algebra κ S] [Algebra.FiniteType κ S] [_root_.IsReduced S] {a : S} (ha : a ≠ 0) :
    ∃ f : S →ₐ[κ] κ, f a ≠ 0 := by
  let L := Localization.Away a
  have : Nontrivial L := by
    rw [← not_subsingleton_iff_nontrivial]
    intro h
    have h0 : algebraMap S L a = algebraMap S L 0 := Subsingleton.elim _ _
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers a) L).mp h0
    simp only [mul_zero] at hn
    exact ha (eq_zero_of_pow_eq_zero ((pow_succ a n).trans hn))
  have : Algebra.FinitePresentation S L := IsLocalization.Away.finitePresentation a
  have : Algebra.FiniteType κ L := .trans (S := S) inferInstance inferInstance
  obtain ⟨m, hm⟩ := Ideal.exists_maximal L
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing κ (L ⧸ m)
  let f : L →ₐ[κ] κ := (IsAlgClosed.lift : L ⧸ m →ₐ[κ] κ).comp (Ideal.Quotient.mkₐ κ m)
  refine ⟨f.comp (IsScalarTower.toAlgHom κ S L), ?_⟩
  exact ((IsLocalization.Away.algebraMap_isUnit a).map f).ne_zero

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsAlgClosed (ResidueField R)]

/-- Let `B` be a smooth domain over a henselian discrete valuation ring `R` with algebraically
closed residue field, with non-zero special fibre. For every `g ≠ 0` in `B` there is an `R`-point
of `B` at which `g` does not vanish. -/
theorem exists_algHom_ne_zero (B : Type) [CommRing B] [IsDomain B] [Algebra R B]
    [Algebra.Smooth R B] {ϖ : R} (hϖ : Irreducible ϖ) (hB : ¬ IsUnit (algebraMap R B ϖ)) {g : B}
    (hg : g ≠ 0) : ∃ φ : B →ₐ[R] R, φ g ≠ 0 := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  obtain ⟨a, hga, ha⟩ :=
    (FiniteMultiplicity.of_not_isUnit hB hg).exists_eq_pow_mul_and_not_dvd
  -- the special fibre
  let S := ResidueField R ⊗[R] B
  have := isReduced_of_smooth (ResidueField R) S
  have haS : (1 : ResidueField R) ⊗ₜ[R] a ≠ 0 := by
    intro h
    have h' : Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R B)) a = 0 :=
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (maximalIdeal R)).injective
        ((Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk ..).trans
          (h.trans (map_zero _).symm))
    rw [Ideal.Quotient.eq_zero_iff_mem, hϖ.maximalIdeal_eq, Ideal.map_span,
      Set.image_singleton, Ideal.mem_span_singleton] at h'
    exact ha h'
  obtain ⟨f, hf⟩ := exists_algHom_ne_zero_of_isReduced (ResidueField R) S haS
  obtain ⟨φ, hφ⟩ := OAI.NumberTheory.Transcendence.Hensel.smooth_lift (A := R) (R := R)
    ((f.restrictScalars R).comp Algebra.TensorProduct.includeRight)
  refine ⟨φ, ?_⟩
  have hφa : φ a ≠ 0 := by
    intro h
    have := hφ a
    rw [h, map_zero] at this
    exact hf this.symm
  rw [hga, map_mul, map_pow, AlgHom.commutes]
  exact mul_ne_zero (pow_ne_zero _ hϖ.ne_zero) hφa

end Algebra

/-! ### The statements for schemes -/

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
  [IsAlgClosed (ResidueField R)]

/-- **Sections are dense in the generic fibre.** Let `W` be a smooth integral scheme over a
henselian discrete valuation ring `R` with algebraically closed residue field, with non-empty
special fibre. For every non-empty open `O ⊆ W` there is a section of `W → Spec R` that maps the
generic point of `Spec R` into `O`. -/
theorem exists_section_mem {W : Scheme.{0}} (p : W ⟶ Spec (.of R)) [Smooth p]
    [AlgebraicGeometry.IsIntegral W] {y : W} (hy : p y = closedPoint R) (O : W.Opens)
    (hO : (O : Set W).Nonempty) :
    ∃ w : Spec (.of R) ⟶ W, w ≫ p = 𝟙 _ ∧ w (⊥ : PrimeSpectrum R) ∈ O := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : W.Opens) from trivial)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have : Nonempty U := ⟨⟨y, hyU⟩⟩
  let B : Type := Γ(W, U)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (hU.fromSpec ≫ p)
  let : Algebra R B := φ.hom.toAlgebra
  have hsm : Smooth (Spec.map φ) := by rw [hφ]; infer_instance
  have : Algebra.Smooth R B := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp hsm
  -- the point `y` of the special fibre
  obtain ⟨y', hy'⟩ : y ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  have hB : ¬ IsUnit (algebraMap R B ϖ) := by
    intro h
    have h₁ : Spec.map φ y' = closedPoint R := by
      rw [hφ, Scheme.Hom.comp_apply, hy', hy]
    have h₂ : ϖ ∈ (Spec.map φ y').asIdeal := by
      rw [h₁]
      exact hϖ.maximalIdeal_eq.ge (Ideal.mem_span_singleton_self _)
    exact y'.2.ne_top (Ideal.eq_top_of_isUnit_mem _ h₂ h)
  -- a function whose non-vanishing locus lies in `O`
  obtain ⟨z, hzU, hzO⟩ := nonempty_preirreducible_inter U.isOpen O.isOpen ⟨y, hyU⟩ hO
  obtain ⟨z', hz'⟩ : z ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hzg, hgO⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
    (show z' ∈ ((hU.fromSpec ⁻¹ᵁ O : (Spec Γ(W, U)).Opens) : Set _) from
      (show hU.fromSpec z' ∈ O from hz' ▸ hzO)) (hU.fromSpec ⁻¹ᵁ O).isOpen
  have hg : (g : B) ≠ 0 := by
    rintro rfl
    exact hzg (zero_mem _)
  obtain ⟨ψ, hψ⟩ := exists_algHom_ne_zero B hϖ hB hg
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hU.fromSpec, ?_, ?_⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext r
    exact ψ.commutes r
  · exact hgO (show ψ g ∉ (⊥ : Ideal R) from hψ)

section Fibres

open OAI.NumberTheory.Transcendence

variable (W : SFT (Spec (.of R))) [Smooth W.π]

/-- **Sections are dense in the special fibre.** A smooth scheme `W` over a henselian local ring
`R` with algebraically closed residue field has a point in `W(R)` that reduces into a given
non-empty open subset of its special fibre. -/
theorem exists_special {u : Sp (ResidueField R) ⟶ Spec (.of R)}
    (hu : u = Spec.map (CommRingCat.ofHom (residue R)))
    (O : (W.baseChange u).X.Opens) (hO : (O : Set (W.baseChange u).X).Nonempty) :
    ∃ (w : SFT.base _ ⟶ W) (b : SFT.base (Sp (ResidueField R)) ⟶ W.baseChange u),
      b.hom ≫ (W.cart _).hom = u ≫ w.hom ∧
        Set.range b.hom ⊆ (O : Set (W.baseChange u).X) := by
  subst hu
  let Y := W.baseChange (Spec.map (CommRingCat.ofHom (residue R)))
  have : JacobsonSpace Y.X := LocallyOfFiniteType.jacobsonSpace Y.π
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints hO O.isOpen.isLocallyClosed
  let b : SFT.base (Sp (ResidueField R)) ⟶ Y :=
    ⟨pointOfClosedPoint Y.π y hc, pointOfClosedPoint_comp Y.π y hc⟩
  have he : W.π.pt ⟨b.hom ≫ (W.cart _).hom⟩ = (Scheme.pt.mk (𝟙 (Sp R))).map (residue R) := by
    apply Scheme.pt.ext
    show (b.hom ≫ (W.cart _).hom) ≫ W.π = Sp.map (residue R) ≫ 𝟙 _
    rw [Category.assoc, SFT.Cart.over, b.over_assoc, Category.comp_id]
    exact Category.id_comp _
  obtain ⟨w, hw, hw'⟩ := (W.π.smoothAt _).exists_lift_henselian residue_surjective he
  refine ⟨⟨w.hom, congrArg Scheme.pt.hom hw'⟩, b, (congrArg Scheme.pt.hom hw).symm, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact (pointOfClosedPoint_apply Y.π y hc z).symm ▸ hy

omit [HenselianLocalRing R] [IsAlgClosed (ResidueField R)] in
/-- The generic point `Spec Ω → Spec R` of a discrete valuation ring is universally open. -/
theorem universallyOpen_generic (Ω : Type) [Field Ω] [Algebra (FractionRing R) Ω] :
    UniversallyOpen (Spec.map (CommRingCat.ofHom (algebraMap (FractionRing R) Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have : IsLocalization.Away ϖ (FractionRing R) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      exact ((IsFractionRing.injective R (FractionRing R)).ne_iff' (map_zero _)
        |>.mpr (pow_ne_zero n hϖ.ne_zero)).isUnit
    · intro z
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
      have hb0 := nonZeroDivisors.ne_zero hb
      obtain ⟨n, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
      refine ⟨⟨a * ↑v⁻¹, ⟨ϖ ^ n, n, rfl⟩⟩, ?_⟩
      have hb' : algebraMap R (FractionRing R) b ≠ 0 :=
        (IsFractionRing.injective R (FractionRing R)).ne_iff' (map_zero _) |>.mpr hb0
      show _ * algebraMap R _ (ϖ ^ n) = algebraMap R _ (a * ↑v⁻¹)
      rw [div_mul_eq_mul_div, div_eq_iff hb', ← map_mul, ← map_mul]
      congr 1
      rw [hv]
      calc a * ϖ ^ n = a * ϖ ^ n * (↑v⁻¹ * ↑v) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    · intro a b h
      exact ⟨1, by rw [IsFractionRing.injective R (FractionRing R) h]⟩
  have := IsOpenImmersion.of_isLocalization (S := FractionRing R) ϖ
  infer_instance

variable {Ω : Type} [Field Ω] [Algebra (FractionRing R) Ω]

/-- **Sections are dense in the geometric generic fibre.** Let `W` be a smooth scheme over a
henselian discrete valuation ring `R` with algebraically closed residue field, with non-empty
special fibre, and `Ω` an extension of the fraction field of `R` such that `W_Ω` is integral. Then
for every non-empty open `O ⊆ W_Ω` there is a point of `W(R)` whose base change to `Ω` lies in
`O`. -/
theorem exists_geometric [Surjective W.π] {u : Sp Ω ⟶ Spec (.of R)}
    (hu : u = Spec.map (CommRingCat.ofHom (algebraMap (FractionRing R) Ω)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))))
    [AlgebraicGeometry.IsIntegral (W.baseChange u).X]
    (O : (W.baseChange u).X.Opens) (hO : (O : Set (W.baseChange u).X).Nonempty) :
    ∃ (w : SFT.base _ ⟶ W) (b : SFT.base (Sp Ω) ⟶ W.baseChange u),
      b.hom ≫ (W.cart _).hom = u ≫ w.hom ∧ Set.range b.hom ⊆ (O : Set (W.baseChange u).X) := by
  have huo : UniversallyOpen u := hu ▸ universallyOpen_generic Ω
  have hub (z : Sp Ω) : u z = (⊥ : PrimeSpectrum R) := by
    rw [hu]
    apply PrimeSpectrum.ext
    ext a
    have hz : z = (⊥ : PrimeSpectrum Ω) := Subsingleton.elim _ _
    subst hz
    show algebraMap (FractionRing R) Ω (algebraMap R (FractionRing R) a) = 0 ↔ a = 0
    rw [map_eq_zero, map_eq_zero_iff _ (IsFractionRing.injective R _)]
  let c := W.cart u
  have hco : IsOpenMap c.hom := by
    have : UniversallyOpen c.hom := MorphismProperty.of_isPullback c.pb.flip huo
    exact c.hom.isOpenMap
  -- `W` is integral
  have hrange : Set.range c.hom = W.π ⁻¹' {(⊥ : PrimeSpectrum R)} := by
    have h : Set.range c.hom = W.π ⁻¹' Set.range u := Scheme.Pullback.range_fst (f := W.π) (g := u)
    rw [h]
    congr 1
    ext a
    constructor
    · rintro ⟨z, rfl⟩
      exact hub z
    · rintro rfl
      exact ⟨(⊥ : PrimeSpectrum Ω), hub _⟩
  have hdense : DenseRange c.hom := by
    rw [DenseRange, hrange, dense_iff_inter_open]
    intro V hV hVne
    have hV' : IsOpen (W.π '' V) := W.π.isOpenMap V hV
    obtain ⟨a, ha⟩ := hVne.image W.π
    obtain ⟨v, hv, hva⟩ : (⊥ : PrimeSpectrum R) ∈ W.π '' V :=
      ((PrimeSpectrum.le_iff_specializes _ _).mp
        (show (⊥ : PrimeSpectrum R) ≤ a from fun _ h ↦ h ▸ zero_mem _)).mem_open hV' ha
    exact ⟨v, hv, hva⟩
  have : IrreducibleSpace W.X := by
    rw [irreducibleSpace_def]
    show IsIrreducible Set.univ
    rw [← hdense.closure_eq, ← Set.image_univ]
    exact ((irreducibleSpace_def _).mp inferInstance).image _ c.hom.continuous.continuousOn
      |>.closure
  have : GeometricallyReduced W.π := by
    refine ⟨fun K _ y Z fst snd h ↦ ?_⟩
    have : Smooth snd := MorphismProperty.of_isPullback h inferInstance
    exact @isReduced_of_isReduced_stalk Z fun x ↦
      have := Scheme.Hom.isDomain_os (k := K) snd x
      inferInstanceAs (_root_.IsReduced (Z.Os x))
  have : AlgebraicGeometry.IsReduced W.X :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian W.π
  have : AlgebraicGeometry.IsIntegral W.X := isIntegral_of_irreducibleSpace_of_isReduced _
  -- a section through the image of `O`
  obtain ⟨y, hy⟩ := W.π.surjective (closedPoint R)
  obtain ⟨w, hw, o, hoO, ho⟩ := exists_section_mem W.π hy ⟨c.hom '' O, hco _ O.isOpen⟩
    (hO.image c.hom)
  let w' : SFT.base _ ⟶ W := ⟨w, hw⟩
  let b : SFT.base (Sp Ω) ⟶ W.baseChange u :=
    ⟨c.pb.lift (u ≫ w) (𝟙 _) (by rw [Category.assoc, hw, Category.comp_id, Category.id_comp]),
      c.pb.lift_snd _ _ _⟩
  have hb : b.hom ≫ c.hom = u ≫ w := c.pb.lift_fst _ _ _
  refine ⟨w', b, hb, ?_⟩
  -- the point `o` of `O` above `w` is the base change of `w`
  have hpb : IsPullback u b.hom w c.hom := by
    refine IsPullback.of_bot (v₂₁ := (W.baseChange u).π) (v₂₂ := W.π) (h₃₁ := u) ?_ hb.symm c.pb
    rw [hw, show b.hom ≫ (W.baseChange u).π = 𝟙 _ from b.over]
    exact .id_vert u
  have hob : o ∈ Set.range b.hom := by
    obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := w) (g := c.hom)
      (⊥ : PrimeSpectrum R) o ho.symm
    refine ⟨hpb.isoPullback.inv z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_snd, hz]
  obtain ⟨z, rfl⟩ := hob
  rintro _ ⟨z', rfl⟩
  rwa [Subsingleton.elim z' z]

end Fibres

end SectionConjecture.HenselianSections
