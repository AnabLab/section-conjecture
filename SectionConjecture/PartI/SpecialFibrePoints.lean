import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FlatMono
import OAI.NumberTheory.ShaAV.Statement.AbVar
import SectionConjecture.Foundations.Jacobian
import TauCeti.AlgebraicGeometry.Fibers
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import TauCeti.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.SpecialFiber.Basic

/-!
# The points of the special fibre of a smooth scheme over a local ring (step D3.8 of #869)

The parts (a), (a′) and (d) of `exists_modelDisks` (`ModelDisks.lean`) use that the special fibre
`𝒳_s` of a good model is a smooth curve. This file proves what they need, for any smooth
`π : Y → Spec O` over a local ring `O`. The special fibre enters through a morphism
`φ : Spec W → Y` from a local ring `W` over `O` (for a good model, `W = O_Y`), such that
`ξ = φ(closed point)` specializes to every point of the special fibre. The dimension enters through
the assumption that the residue field `κ(W)` has transcendence degree at most one over `κ(O)`.

* `SpecialFibre.isClosed_singleton`: every point of the special fibre other than `ξ` is closed.
* `SpecialFibre.eq_or_eq_of_specializes`: if `ξ ⤳ z ⤳ y`, then `z = ξ` or `z = y`.
* `SpecialFibre.range_residue_stalkTo_eq_of_le`: let `𝒪_{Y,ξ} → W` be onto. A valuation subring
  `V ≠ κ(W)` of `κ(W)` that contains the residues of `𝒪_{Y,y}`, for a point `y` of the special
  fibre, consists of these residues.

The transcendence degree is bounded by that of the function field:
* `algebraicIndependent_of_residue`: elements of `W` with algebraically independent residues are
  algebraically independent, for a local ring `W` over a valuation ring `O`;
* `ValuationRing.trdeg_residueField_le`: so `trdeg κ(W)/κ(O) ≤ trdeg F/k`, for `W ⊆ F` and
  `k = Frac O`;
* `SmoothProjCurve.trdeg_le_one`: the function field of a curve has transcendence degree at most
  one.

`Scheme.stalkTo f h : 𝒪_{Y,y} → R` is the ring map of a morphism `f : Spec R → Y` from a local ring
`R`, at a point `y` with `f(closed point) ⤳ y`.
-/

noncomputable section

open IsLocalRing AlgebraicGeometry CategoryTheory

namespace SectionConjecture

/-! ### The transcendence degree of the residue field -/

section Residue

variable {O k W F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [Field k] [Algebra O k]
  [IsFractionRing O k] [CommRing W] [IsLocalRing W] [Algebra O W] [IsLocalHom (algebraMap O W)]
  [Field F] [Algebra W F] [FaithfulSMul W F] [Algebra k F] [Algebra O F] [IsScalarTower O k F]
  [IsScalarTower O W F]

/-- **Elements with algebraically independent residues are algebraically independent.** Let `O` be a
valuation ring with fraction field `k`, and `W ⊆ F` a local ring over `O` in an extension `F` of
`k`. If the residues of `x_i ∈ W` are algebraically independent over `κ(O)`, then the `x_i` are
algebraically independent over `k`.

Proof. Divide a relation over `k` by its coefficient of largest valuation. This gives a relation
over `O` with a coefficient `1`, whose reduction is a nontrivial relation between the residues. -/
theorem algebraicIndependent_of_residue {ι : Type*} {x : ι → W}
    (hx : AlgebraicIndependent (ResidueField O) fun i => residue W (x i)) :
    AlgebraicIndependent k fun i => algebraMap W F (x i) := by
  classical
  rw [algebraicIndependent_iff]
  intro f hf
  by_contra hne
  obtain ⟨m₀, hm₀, hmax⟩ := f.support.exists_max_image
    (fun m => ValuationRing.valuation O k (f.coeff m)) (MvPolynomial.support_nonempty.mpr hne)
  have hc : f.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀
  have hint : ∀ m, ∃ a : O, algebraMap O k a = (f.coeff m₀)⁻¹ * f.coeff m := by
    intro m
    refine (ValuationRing.mem_integer_iff O k _).mp ?_
    rw [Valuation.mem_integer_iff, map_mul, map_inv₀]
    by_cases hm : m ∈ f.support
    · exact inv_mul_le_one_of_le₀ (hmax m hm) zero_le
    · rw [MvPolynomial.notMem_support_iff.mp hm, map_zero, mul_zero]
      exact zero_le_one
  choose a ha using hint
  -- `g` is `f`, divided by its coefficient at `m₀`
  let g : MvPolynomial ι O := ∑ m ∈ f.support, MvPolynomial.monomial m (a m)
  have hg : g.map (algebraMap O k) = MvPolynomial.C (f.coeff m₀)⁻¹ * f := by
    ext m
    simp only [g, map_sum, MvPolynomial.map_monomial, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, Finset.sum_ite_eq', ha, MvPolynomial.coeff_C_mul]
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
  have hgc : g.coeff m₀ = 1 := by
    apply IsFractionRing.injective O k
    rw [← MvPolynomial.coeff_map, hg, MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]
  have h1 : MvPolynomial.aeval (fun i => algebraMap W F (x i)) g = 0 := by
    have h : MvPolynomial.aeval (fun i => algebraMap W F (x i)) (g.map (algebraMap O k)) = 0 := by
      rw [hg, map_mul, hf, mul_zero]
    rwa [MvPolynomial.aeval_map_algebraMap] at h
  have h2 : MvPolynomial.aeval x g = 0 := by
    apply FaithfulSMul.algebraMap_injective W F
    rw [map_zero, ← h1]
    exact (MvPolynomial.aeval_algebraMap_apply F x g).symm
  have h3 : MvPolynomial.aeval (fun i => residue W (x i)) (g.map (residue O)) = 0 := by
    have h : algebraMap W (ResidueField W) (MvPolynomial.aeval x g) = 0 := by rw [h2, map_zero]
    rw [← MvPolynomial.aeval_algebraMap_apply] at h
    exact (MvPolynomial.aeval_map_algebraMap (ResidueField O) _ g).trans h
  have h4 : (g.map (residue O)).coeff m₀ = 0 := by
    rw [(algebraicIndependent_iff.mp hx) _ h3, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  rw [MvPolynomial.coeff_map, hgc, map_one] at h4
  exact one_ne_zero h4

end Residue

/-- **The transcendence degree of the residue field.** Let `O` be a valuation ring with fraction
field `k`, and `W ⊆ F` a local ring over `O` in an extension `F` of `k`. The transcendence degree of
`κ(W)` over `κ(O)` is at most that of `F` over `k`. -/
theorem _root_.ValuationRing.trdeg_residueField_le {O k W F : Type} [CommRing O] [IsDomain O]
    [ValuationRing O] [Field k] [Algebra O k] [IsFractionRing O k] [CommRing W] [IsLocalRing W]
    [Algebra O W] [IsLocalHom (algebraMap O W)] [Field F] [Algebra W F] [FaithfulSMul W F]
    [Algebra k F] [Algebra O F] [IsScalarTower O k F] [IsScalarTower O W F] :
    Algebra.trdeg (ResidueField O) (ResidueField W) ≤ Algebra.trdeg k F := by
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' (ResidueField O) (ResidueField W)
  choose x hx using fun i => residue_surjective (y i)
  have h : AlgebraicIndependent (ResidueField O) fun i => residue W (x i) := by
    simp only [hx]
    exact hy.1
  rw [← hy.cardinalMk_eq_trdeg]
  exact (algebraicIndependent_of_residue (k := k) (F := F) h).cardinalMk_le_trdeg

/-- A field giving a flat monomorphism to a smooth projective curve is a function
field of one variable over the base field. -/
theorem SmoothProjCurve.isFunctionField_of_flat_mono {K F : Type} [Field K] [Field F] [Algebra K F]
    (X : SmoothProjCurve K) (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left) :
    TauCeti.IsFunctionField K F := by
  obtain ⟨_, _⟩ := hη
  have : IsIntegral X.toOver.left := GeometricallyIntegral.isIntegral_of_subsingleton X.toOver.hom
  let : X.toOver.left.Over (Spec (.of K)) := ⟨X.toOver.hom⟩
  have : LocallyOfFiniteType (X.toOver.left ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType X.toOver.hom)
  obtain ⟨i, hi⟩ := Scheme.Hom.exists_iso_generic_of_flat_mono (K := F) η.left
  have hX : TauCeti.IsFunctionField K X.toOver.left.functionField :=
    (TauCeti.AlgebraicGeometry.isFunctionField_functionField_iff K).mpr X.dim_eq_one
  -- `F → K(X)` is a map of `K`-algebras
  have h : CommRingCat.ofHom (algebraMap K F) ≫ Spec.preimage i.inv =
      CommRingCat.ofHom (algebraMap K X.toOver.left.functionField) := by
    apply Spec.map_injective
    have hw : η.left ≫ X.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K F)) := Over.w η
    rw [Spec.map_comp, Spec.map_preimage, ← hw, ← hi, Category.assoc, Iso.inv_hom_id_assoc]
    exact X.toOver.left.fromSpecStalk_genericPoint_comp_over (k := K)
  let f : F →ₐ[K] X.toOver.left.functionField :=
    ⟨(Spec.preimage i.inv).hom, RingHom.congr_fun (congrArg CommRingCat.Hom.hom h)⟩
  have : IsIso (Spec.preimage i.inv) := by
    have : IsIso (Scheme.Spec.map (Spec.preimage i.inv).op) := by
      change IsIso (Spec.map (Spec.preimage i.inv))
      rw [Spec.map_preimage]
      infer_instance
    exact (isIso_unop_iff (Spec.preimage i.inv).op).2
      (isIso_of_reflects_iso (Spec.preimage i.inv).op Scheme.Spec)
  let e := AlgEquiv.ofBijective f (ConcreteCategory.bijective_of_isIso (Spec.preimage i.inv))
  have := (Algebra.EssFiniteType.iff_of_algEquiv e).mpr hX.essFiniteType
  exact TauCeti.isFunctionField_iff_trdeg_eq_one.mpr (e.trdeg_eq.trans hX.trdeg_eq_one)

/-- The function field `F` of a smooth projective curve `X` over `K`, given by a flat monomorphism
`η : Spec F → X`, has transcendence degree at most one over `K`. -/
theorem SmoothProjCurve.trdeg_le_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (X : SmoothProjCurve K) (η : SAV.spec K F ⟶ X.toOver) (hη : Flat η.left ∧ Mono η.left) :
    Algebra.trdeg K F ≤ 1 :=
  (X.isFunctionField_of_flat_mono η hη).trdeg_eq_one.le

/-! ### The ring map `𝒪_{Y,y} → R` of a morphism `Spec R → Y` -/

section StalkTo

variable {Y : Scheme.{0}} {R : Type} [CommRing R] [IsLocalRing R]

/-- **The ring map `𝒪_{Y,y} → R` of a morphism `f : Spec R → Y`**, for a local ring `R` and a point
`y` that the image of the closed point specializes to: generization, then the map of stalks. -/
def _root_.AlgebraicGeometry.Scheme.stalkTo (f : Spec (.of R) ⟶ Y) {y : Y}
    (h : f (closedPoint R) ⤳ y) : Y.presheaf.stalk y ⟶ .of R :=
  Y.presheaf.stalkSpecializes h ≫ Scheme.stalkClosedPointTo f

/-- `f` factors through `Spec 𝒪_{Y,y}`, by `Scheme.stalkTo f h`. -/
theorem _root_.AlgebraicGeometry.Scheme.specMap_stalkTo (f : Spec (.of R) ⟶ Y) {y : Y}
    (h : f (closedPoint R) ⤳ y) : Spec.map (Scheme.stalkTo f h) ≫ Y.fromSpecStalk y = f := by
  rw [Scheme.stalkTo, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk]

/-- At the image of the closed point, `Scheme.stalkTo f` is Mathlib's `stalkClosedPointTo f`. -/
theorem _root_.AlgebraicGeometry.Scheme.stalkTo_rfl (f : Spec (.of R) ⟶ Y)
    (h : f (closedPoint R) ⤳ f (closedPoint R)) :
    Scheme.stalkTo f h = Scheme.stalkClosedPointTo f := by
  rw [Scheme.stalkTo, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]

/-- `Scheme.stalkTo` is compatible with generization. -/
theorem _root_.AlgebraicGeometry.Scheme.stalkSpecializes_stalkTo (f : Spec (.of R) ⟶ Y) {y z : Y}
    (h : f (closedPoint R) ⤳ y) (hyz : y ⤳ z) :
    Y.presheaf.stalkSpecializes hyz ≫ Scheme.stalkTo f h = Scheme.stalkTo f (h.trans hyz) := by
  rw [Scheme.stalkTo, Scheme.stalkTo, ← Category.assoc, TopCat.Presheaf.stalkSpecializes_comp]

/-- `𝒪_{Y,y} → R` is local if `f` maps the closed point to `y`. -/
theorem _root_.AlgebraicGeometry.Scheme.isLocalHom_stalkTo (f : Spec (.of R) ⟶ Y) {y : Y}
    (h : f (closedPoint R) = y) : IsLocalHom (Scheme.stalkTo f (specializes_of_eq h)).hom := by
  subst h
  rw [Scheme.stalkTo_rfl]
  infer_instance

/-- **`Scheme.stalkTo` depends only on the generic point.** If `f : Spec R → Y` and
`f' : Spec R' → Y` agree on `Spec S`, then so do the ring maps `𝒪_{Y,y} → R → S` and
`𝒪_{Y,y} → R' → S`: ring maps out of `𝒪_{Y,y}` are determined by the morphisms to `Y`, as
`Spec 𝒪_{Y,y} → Y` is a monomorphism. -/
theorem _root_.AlgebraicGeometry.Scheme.stalkTo_comp_eq_of_comp_eq {R' S : Type} [CommRing R']
    [IsLocalRing R'] [CommRing S] {f : Spec (.of R) ⟶ Y} {f' : Spec (.of R') ⟶ Y}
    {g : R →+* S} {g' : R' →+* S}
    (e : Spec.map (CommRingCat.ofHom g) ≫ f = Spec.map (CommRingCat.ofHom g') ≫ f') {y : Y}
    (h : f (closedPoint R) ⤳ y) (h' : f' (closedPoint R') ⤳ y) :
    Scheme.stalkTo f h ≫ CommRingCat.ofHom g = Scheme.stalkTo f' h' ≫ CommRingCat.ofHom g' := by
  apply Spec.map_injective
  rw [← cancel_mono (Y.fromSpecStalk y), Spec.map_comp, Spec.map_comp, Category.assoc,
    Category.assoc, Scheme.specMap_stalkTo, Scheme.specMap_stalkTo, e]

end StalkTo

/-! ### Smooth schemes over a field with a dominant point of transcendence degree at most one -/

/-- **A discrete valuation ring is a maximal proper subring of its fraction field**, for valuation
rings: a valuation subring `V ≠ K` of `K = Frac A` that contains the image of `A` is that image. -/
theorem _root_.IsDiscreteValuationRing.range_algebraMap_eq_of_le {A K : Type*} [CommRing A]
    [IsDomain A] [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    {V : ValuationSubring K} (hV : V ≠ ⊤) (hle : (algebraMap A K).range ≤ V.toSubring) :
    (algebraMap A K).range = V.toSubring := by
  let V₀ := ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring
  have : IsDiscreteValuationRing V₀ :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (IsDiscreteValuationRing.equivValuationSubring (A := A) (K := K))
  have h : (algebraMap A K).range = V₀.toSubring := by
    rw [RingHom.range_eq_map]
    exact IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring
  have hle' : V₀ ≤ V := by
    rw [h] at hle
    exact hle
  rw [h, ValuationSubring.eq_of_le_of_ne_top V₀ hle' hV]

namespace SpecialFibre

section Curve

open Order

variable {κ E : Type} [Field κ] [Field E] {Z : Scheme.{0}} (q : Z ⟶ Spec (.of κ))
  [Smooth q] (ψ : Spec (.of E) ⟶ Z) (hgen : ∀ z : Z, ψ (closedPoint E) ⤳ z)

include q hgen in
/-- A smooth scheme over a field with a point that specializes to every point is integral. -/
private theorem isIntegral_of_forall_specializes : IsIntegral Z := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian q
  have hreg : ∀ z : Z, IsRegularLocalRing (Z.presheaf.stalk z) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth q
  have : IsReduced Z := isReduced_of_isReduced_stalk Z
  have : IrreducibleSpace Z := by
    have h : closure {ψ (closedPoint E)} = Set.univ :=
      Set.eq_univ_of_forall fun z => (hgen z).mem_closure
    rw [irreducibleSpace_def, Set.top_eq_univ, ← h]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

variable [Algebra κ E] (hψ : ψ ≫ q = Spec.map (CommRingCat.ofHom (algebraMap κ E)))
  (htr : Algebra.trdeg κ E ≤ 1)

include q hgen hψ htr in
-- `dim Z = trdeg K(Z)/κ ≤ trdeg E/κ ≤ 1`
private theorem coheight_le_one (z : Z) : coheight z ≤ 1 := by
  have : IsIntegral Z := isIntegral_of_forall_specializes q ψ hgen
  let : Z.Over (Spec (.of κ)) := ⟨q⟩
  have : LocallyOfFiniteType (Z ↘ Spec (.of κ)) := inferInstanceAs (LocallyOfFiniteType q)
  let b : Z.functionField ⟶ .of E := Scheme.stalkTo ψ (hgen (genericPoint Z))
  have hb : CommRingCat.ofHom (algebraMap κ Z.functionField) ≫ b =
      CommRingCat.ofHom (algebraMap κ E) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← Scheme.fromSpecStalk_genericPoint_comp_over (k := κ) (X := Z), ← hψ,
      ← Category.assoc]
    congr 1
    exact Scheme.specMap_stalkTo ψ (hgen (genericPoint Z))
  let f : Z.functionField →ₐ[κ] E :=
    ⟨b.hom, RingHom.congr_fun (congrArg CommRingCat.Hom.hom hb)⟩
  have h1 : Algebra.trdeg κ Z.functionField ≤ 1 :=
    (trdeg_le_of_injective f f.toRingHom.injective).trans htr
  have h2 := (TauCeti.coheight_le_topologicalKrullDim z).trans_eq
    (TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField κ (X := Z))
  have h3 : (Algebra.trdeg κ Z.functionField).toNat ≤ 1 := by
    simpa using Cardinal.toNat_le_toNat h1 Cardinal.one_lt_aleph0
  have h4 : (coheight z : WithBot ℕ∞) ≤ 1 := h2.trans (by exact_mod_cast h3)
  exact_mod_cast h4

include q hgen hψ htr in
private theorem coheight_eq_one {z : Z} (hz : z ≠ ψ (closedPoint E)) : coheight z = 1 := by
  refine le_antisymm (coheight_le_one q ψ hgen hψ htr z)
    (Order.one_le_iff_ne_zero.mpr fun h => hz ?_)
  exact (Specializes.antisymm (coheight_eq_zero.mp h (hgen z)) (hgen z)).eq

include q hψ htr in
-- The local ring at `z` is a discrete valuation ring with fraction field `E`.
private theorem range_stalkTo_eq_of_le
    (hsurj : Function.Surjective (Scheme.stalkClosedPointTo ψ).hom)
    {z : Z} (hz : z ≠ ψ (closedPoint E)) {V : ValuationSubring E} (hV : V ≠ ⊤)
    (hle : (Scheme.stalkTo ψ (hgen z)).hom.range ≤ V.toSubring) :
    (Scheme.stalkTo ψ (hgen z)).hom.range = V.toSubring := by
  have : IsIntegral Z := isIntegral_of_forall_specializes q ψ hgen
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian q
  have hreg : ∀ z : Z, IsRegularLocalRing (Z.presheaf.stalk z) :=
    TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth q
  have hdvr : IsDiscreteValuationRing (Z.presheaf.stalk z) :=
    TauCeti.AlgebraicGeometry.CodimensionOnePoint.isDiscreteValuationRing_stalk
      ⟨z, coheight_eq_one q ψ hgen hψ htr hz⟩
  let a : Z.presheaf.stalk z ⟶ .of E := Scheme.stalkTo ψ (hgen z)
  let b : Z.functionField ⟶ .of E := Scheme.stalkTo ψ (hgen (genericPoint Z))
  let : Algebra (Z.presheaf.stalk z) E := a.hom.toAlgebra
  have hab : b.hom.comp (algebraMap (Z.presheaf.stalk z) Z.functionField) = a.hom :=
    congrArg CommRingCat.Hom.hom
      (Scheme.stalkSpecializes_stalkTo ψ (hgen (genericPoint Z)) (genericPoint_specializes z))
  have hb : Function.Bijective b.hom := by
    refine ⟨b.hom.injective, fun e => ?_⟩
    obtain ⟨t, rfl⟩ := hsurj e
    have h := Scheme.stalkSpecializes_stalkTo ψ (hgen (genericPoint Z))
      (genericPoint_specializes (ψ (closedPoint E)))
    rw [Scheme.stalkTo_rfl] at h
    exact ⟨_, congrArg (fun g => g.hom t) h⟩
  let e : Z.functionField ≃ₐ[Z.presheaf.stalk z] E :=
    AlgEquiv.ofBijective ⟨b.hom, RingHom.congr_fun hab⟩ hb
  have : IsFractionRing (Z.presheaf.stalk z) E :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors (Z.presheaf.stalk z)) e
  exact IsDiscreteValuationRing.range_algebraMap_eq_of_le (A := Z.presheaf.stalk z) hV hle

end Curve

/-! ### The special fibre of a smooth scheme over a local ring -/

variable {O W : Type} [CommRing O] [IsLocalRing O] [CommRing W] [IsLocalRing W] [Algebra O W]
  [IsLocalHom (algebraMap O W)] {Y : Scheme.{0}} (π : Y ⟶ Spec (.of O)) (φ : Spec (.of W) ⟶ Y)
  (hφ : φ ≫ π = Spec.map (CommRingCat.ofHom (algebraMap O W)))

include hφ in
private theorem specMap_residue_comp_comp :
    (Spec.map (CommRingCat.ofHom (residue W)) ≫ φ) ≫ π =
      Spec.map (CommRingCat.ofHom (algebraMap (ResidueField O) (ResidueField W))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O (ResidueField O))) := by
  rw [Category.assoc, hφ, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp]
  congr 2

-- The morphism `Spec κ(W) → Y_s` that `φ` induces on closed points.
private def lift : Spec (.of (ResidueField W)) ⟶ (TauCeti.specialFiber O π).left :=
  Limits.pullback.lift (Spec.map (CommRingCat.ofHom (residue W)) ≫ φ)
    (Spec.map (CommRingCat.ofHom (algebraMap (ResidueField O) (ResidueField W))))
    (specMap_residue_comp_comp π φ hφ)

private theorem lift_specialFiberι : lift π φ hφ ≫ TauCeti.specialFiberι O π =
    Spec.map (CommRingCat.ofHom (residue W)) ≫ φ :=
  Limits.pullback.lift_fst _ _ _

private theorem lift_hom : lift π φ hφ ≫ (TauCeti.specialFiber O π).hom =
    Spec.map (CommRingCat.ofHom (algebraMap (ResidueField O) (ResidueField W))) :=
  Limits.pullback.lift_snd _ _ _

private theorem specialFiberι_lift_closedPoint :
    TauCeti.specialFiberι O π (lift π φ hφ (closedPoint (ResidueField W))) =
      φ (closedPoint W) := by
  have : IsLocalHom (CommRingCat.ofHom (residue W)).hom :=
    inferInstanceAs (IsLocalHom (residue W))
  have h : (lift π φ hφ ≫ TauCeti.specialFiberι O π) (closedPoint (ResidueField W)) =
      φ (Spec.map (CommRingCat.ofHom (residue W)) (closedPoint (ResidueField W))) :=
    congrArg (fun g => g (closedPoint (ResidueField W))) (lift_specialFiberι π φ hφ)
  exact h.trans (congrArg φ Spec_closedPoint)

/-- The special fibre consists of the points over the closed point: it is Mathlib's fibre at the
closed point. This is TauCeti's `range_specialFiberι`, with its proof; its file
(`SpecialFiber/Components`) is not imported here, as it is heavy. -/
private theorem range_specialFiberι :
    Set.range (TauCeti.specialFiberι O π) = {y | π y = closedPoint O} := by
  rw [← TauCeti.specialFiberIsoFiberClosedPoint_hom_fiberι (.of O) π, Scheme.Hom.comp_base,
    TopCat.coe_comp, (TauCeti.specialFiberIsoFiberClosedPoint (.of O) π).hom.surjective.range_comp]
  exact Scheme.Hom.range_fiberι π (closedPoint O)

include hφ in
/-- A specialization of the image `ξ` of the closed point of `Spec W` lies in the special fibre. -/
theorem apply_eq_closedPoint {y : Y} (hy : φ (closedPoint W) ⤳ y) : π y = closedPoint O := by
  have : IsLocalHom (CommRingCat.ofHom (algebraMap O W)).hom :=
    inferInstanceAs (IsLocalHom (algebraMap O W))
  have h : π (φ (closedPoint W)) = closedPoint O :=
    (congrArg (fun g => g (closedPoint W)) hφ).trans Spec_closedPoint
  have h' : closedPoint O ⤳ π y := h ▸ hy.map π.continuous
  exact ((specializes_closedPoint (π y)).antisymm h').eq

variable [Smooth π] (hgen : ∀ y : Y, π y = closedPoint O → φ (closedPoint W) ⤳ y)
  (htr : Algebra.trdeg (ResidueField O) (ResidueField W) ≤ 1)

omit [Smooth π] in
include hgen in
private theorem lift_closedPoint_specializes (z : (TauCeti.specialFiber O π).left) :
    lift π φ hφ (closedPoint (ResidueField W)) ⤳ z := by
  have := TauCeti.isClosedImmersion_specialFiberι O π
  rw [← (TauCeti.specialFiberι O π).isClosedEmbedding.isInducing.specializes_iff,
    specialFiberι_lift_closedPoint]
  exact hgen _ ((range_specialFiberι π).le ⟨z, rfl⟩)

include hφ hgen htr

/-- **The points of the special fibre other than its generic point are closed.** Let `Y` be smooth
over the local ring `O`, and `φ : Spec W → Y` a morphism over `O` from a local ring `W` over `O`,
such that `ξ = φ(closed point)` specializes to every point of the special fibre. If `κ(W)` has
transcendence degree at most one over `κ(O)`, then every point `y ≠ ξ` of the special fibre is
closed in `Y`.

Proof. The special fibre is regular and irreducible, hence integral. `Spec κ(W)` maps to its generic
point, so its function field embeds in `κ(W)`, and its dimension is at most one. -/
theorem isClosed_singleton {y : Y} (hy : φ (closedPoint W) ⤳ y) (hne : y ≠ φ (closedPoint W)) :
    IsClosed ({y} : Set Y) := by
  have := TauCeti.isClosedImmersion_specialFiberι O π
  have : Smooth (TauCeti.specialFiber O π).hom := by
    rw [TauCeti.specialFiber_hom]
    infer_instance
  obtain ⟨z, rfl⟩ := (range_specialFiberι π).ge (apply_eq_closedPoint π φ hφ hy)
  have hz : z ≠ lift π φ hφ (closedPoint (ResidueField W)) := by
    rintro rfl
    exact hne (specialFiberι_lift_closedPoint π φ hφ)
  have hψ := lift_closedPoint_specializes π φ hφ hgen
  have hc : IsClosed ({z} : Set (TauCeti.specialFiber O π).left) :=
    TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
      (coheight_le_one (TauCeti.specialFiber O π).hom (lift π φ hφ) hψ (lift_hom π φ hφ) htr)
      (coheight_eq_one (TauCeti.specialFiber O π).hom (lift π φ hφ) hψ (lift_hom π φ hφ) htr hz)
  simpa using (TauCeti.specialFiberι O π).isClosedEmbedding.isClosedMap _ hc

/-- **The special fibre is a curve**, in terms of specializations: in the situation of
`isClosed_singleton`, if `ξ ⤳ z ⤳ y`, then `z = ξ` or `z = y`. -/
theorem eq_or_eq_of_specializes {z y : Y} (hz : φ (closedPoint W) ⤳ z) (hzy : z ⤳ y) :
    z = φ (closedPoint W) ∨ z = y := by
  by_cases h : z = φ (closedPoint W)
  · exact Or.inl h
  · exact Or.inr (hzy.mem_closed (isClosed_singleton π φ hφ hgen htr hz h) rfl).symm

/-- **The local rings of the special fibre are maximal proper subrings of its function field**, for
valuation rings. In the situation of `isClosed_singleton`, let also `𝒪_{Y,ξ} → W` be onto. Let `y`
be a point of the special fibre and `V ≠ κ(W)` a valuation subring of `κ(W)` that contains the
residues of the elements of `𝒪_{Y,y}`. Then `V` consists of these residues.

Proof. The residues form the local ring of the special fibre at `y`. For `y = ξ` this is `κ(W)`, so
there is no such `V`. Otherwise it is a discrete valuation ring with fraction field `κ(W)`. -/
theorem range_residue_stalkTo_eq_of_le
    (hsurj : Function.Surjective (Scheme.stalkClosedPointTo φ).hom) {y : Y}
    (hy : φ (closedPoint W) ⤳ y) {V : ValuationSubring (ResidueField W)} (hV : V ≠ ⊤)
    (hle : ((residue W).comp (Scheme.stalkTo φ hy).hom).range ≤ V.toSubring) :
    ((residue W).comp (Scheme.stalkTo φ hy).hom).range = V.toSubring := by
  have := TauCeti.isClosedImmersion_specialFiberι O π
  have : Smooth (TauCeti.specialFiber O π).hom := by
    rw [TauCeti.specialFiber_hom]
    infer_instance
  let j := TauCeti.specialFiberι O π
  let ψ := lift π φ hφ
  have hψ : ∀ w, ψ (closedPoint (ResidueField W)) ⤳ w := lift_closedPoint_specializes π φ hφ hgen
  have hj : j (ψ (closedPoint (ResidueField W))) = φ (closedPoint W) :=
    specialFiberι_lift_closedPoint π φ hφ
  -- `𝒪_{Y,ξ} → κ(W)` is onto
  have hξ (h : φ (closedPoint W) ⤳ j (ψ (closedPoint (ResidueField W)))) :
      Function.Surjective ((residue W).comp (Scheme.stalkTo φ h).hom) := by
    intro e
    obtain ⟨r, rfl⟩ := residue_surjective e
    obtain ⟨t, rfl⟩ := hsurj r
    have h1 := Scheme.stalkSpecializes_stalkTo φ h (specializes_of_eq hj)
    rw [Scheme.stalkTo_rfl] at h1
    exact ⟨Y.presheaf.stalkSpecializes (specializes_of_eq hj) t,
      congrArg (fun g => residue W (g.hom t)) h1⟩
  -- the maps `𝒪_{Y,y} → κ(W)` factor through the local rings of the special fibre
  have key (w) (h : φ (closedPoint W) ⤳ j w) :
      j.stalkMap w ≫ Scheme.stalkTo ψ (hψ w) =
        Scheme.stalkTo φ h ≫ CommRingCat.ofHom (residue W) := by
    apply Spec.map_injective
    rw [← cancel_mono (Y.fromSpecStalk (j w)), Spec.map_comp, Spec.map_comp, Category.assoc,
      Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, Scheme.specMap_stalkTo,
      ← Category.assoc, Scheme.specMap_stalkTo]
    exact lift_specialFiberι π φ hφ
  obtain ⟨z, rfl⟩ := (range_specialFiberι π).ge (apply_eq_closedPoint π φ hφ hy)
  by_cases hz : z = ψ (closedPoint (ResidueField W))
  · subst hz
    refine absurd (top_le_iff.mp fun e _ => ?_) hV
    exact hle (hξ hy e)
  have hsurj' : Function.Surjective (Scheme.stalkClosedPointTo ψ).hom := by
    intro e
    obtain ⟨t, rfl⟩ := hξ (specializes_of_eq hj.symm) e
    have h := key _ (specializes_of_eq hj.symm)
    rw [Scheme.stalkTo_rfl] at h
    exact ⟨j.stalkMap _ t, congrArg (fun g => g.hom t) h⟩
  have hr : ((residue W).comp (Scheme.stalkTo φ hy).hom).range =
      (Scheme.stalkTo ψ (hψ z)).hom.range := by
    refine (congrArg (fun g => g.hom.range) (key z hy)).symm.trans ?_
    ext e
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨j.stalkMap z t, rfl⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨t, rfl⟩ := j.stalkMap_surjective z t
      exact ⟨t, rfl⟩
  rw [hr] at hle ⊢
  exact range_stalkTo_eq_of_le (TauCeti.specialFiber O π).hom ψ hψ (lift_hom π φ hφ) htr hsurj' hz
    hV hle

end SpecialFibre

end SectionConjecture
