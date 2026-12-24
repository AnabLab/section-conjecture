import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.AbelianVarieties.Points
import SectionConjecture.AbelianVarieties.ReductionMod
import SectionConjecture.PartI.MetroLevels

/-!
# Closed sets and congruences on a good model

In the proof of Lemma 2.5 in §2, the unramified limit belongs to the closed
image of the cover. Extend the closed subset to the good model, then use
separation by powers of `p` on its inverse image in the valuation ring.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SectionConjecture Topology

namespace SAV.AbVar.GoodModel

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)

/-- The morphism from the abelian variety to its good model identifying it with the generic
fibre. -/
noncomputable def genericInclusion : A.sch.left ⟶ 𝒜.sch.left :=
  𝒜.generic.inv.left ≫ pullback.fst 𝒜.sch.hom (Spec.map (CommRingCat.ofHom (algebraMap O k)))

/-- The generic fibre has the subspace topology from the good model. -/
theorem isEmbedding_genericInclusion : IsEmbedding 𝒜.genericInclusion := by
  let : IsPreimmersion (Spec.map (CommRingCat.ofHom (algebraMap O k))) :=
    IsPreimmersion.of_isLocalization (nonZeroDivisors O)
  let : IsIso 𝒜.generic.inv.left :=
    inferInstanceAs (IsIso ((Over.forget _).map 𝒜.generic.inv))
  unfold genericInclusion
  exact Scheme.Hom.isEmbedding _

/-- Each closed subset of the generic fibre is the inverse image of a closed subset of the
model. -/
theorem exists_closed_preimage_genericInclusion (S : Set A.sch.left) (hS : IsClosed S) :
    ∃ T : Set 𝒜.sch.left, IsClosed T ∧ 𝒜.genericInclusion ⁻¹' T = S :=
  𝒜.isEmbedding_genericInclusion.isInducing.isClosed_iff.mp hS

variable {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

/-- The valuative extension of a generic point restricts to that point followed by the inclusion
of the generic fibre. -/
theorem extend_spec (hW : W.comap (algebraMap k Ω) = O) (x : A.Point Ω) :
    Spec.map (CommRingCat.ofHom (algebraMap W Ω)) ≫
      (Additive.toMul ((𝒜.integralPointEquiv hW).symm (𝒜.genericPoint x))).left =
      (Additive.toMul x).left ≫ 𝒜.genericInclusion := by
  have h := congrArg
    (fun y : 𝒜.PointOf ((algebraMap k Ω).comp (algebraMap O k)) => (Additive.toMul y).left)
    ((𝒜.integralPointEquiv hW).apply_symm_apply (𝒜.genericPoint x))
  change Spec.map (CommRingCat.ofHom (algebraMap W Ω)) ≫
      (Additive.toMul ((𝒜.integralPointEquiv hW).symm (𝒜.genericPoint x))).left =
      (Additive.toMul (𝒜.genericPoint x)).left at h
  rw [h]
  change 𝟙 _ ≫ (((Additive.toMul x).left ≫ 𝒜.generic.inv.left) ≫
    pullback.fst _ _) = _
  rw [Category.id_comp, Category.assoc]
  rfl

/-- On underlying points, restriction of the valuative extension is given by the generic-fibre
embedding. -/
theorem extend_spec_apply (hW : W.comap (algebraMap k Ω) = O) (x : A.Point Ω)
    (t : Spec (.of Ω)) :
    (Additive.toMul ((𝒜.integralPointEquiv hW).symm (𝒜.genericPoint x))).left
        (Spec.map (CommRingCat.ofHom (algebraMap W Ω)) t) =
      𝒜.genericInclusion ((Additive.toMul x).left t) := by
  simpa only [Scheme.Hom.comp_apply] using
    congrArg (fun f : Spec (.of Ω) ⟶ 𝒜.sch.left => f t) (𝒜.extend_spec hW x)

end SAV.AbVar.GoodModel

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData

/-- A map from the spectrum of a domain lands in a closed subset if, modulo each
ideal of a family with zero intersection, it agrees with a map whose generic point
lands in that subset. This is the closedness step of draft §2, lines 429–431. -/
theorem range_subset_of_forall_quotient_eq {R : Type*} [CommRing R] [IsDomain R]
    {Y : Scheme} {S : Set Y} (hS : IsClosed S) (f : Spec (.of R) ⟶ Y)
    {ι : Type*} (I : ι → Ideal R) (hI : (⨅ m, I m) = ⊥)
    (g : ι → (Spec (.of R) ⟶ Y))
    (hfg : ∀ m, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I m))) ≫ f =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I m))) ≫ g m)
    (hg : ∀ m, g m (genericPoint (Spec (.of R))) ∈ S) :
    Set.range f ⊆ S := by
  let X := Spec (.of R)
  let J := vanishingIdeal (⟨S, hS⟩ : TopologicalSpace.Closeds Y)
  let T := J.comap f
  let q (m : ι) := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I m)))
  have hs : (J.support : Set Y) = S := coe_support_vanishingIdeal _
  have hbot (m : ι) : J.comap (g m) = ⊥ := by
    apply support_eq_top_iff.mp
    have hm : (Set.univ : Set X) ⊆ g m ⁻¹' S :=
      ((genericPoint_spec X).mem_closed_set_iff (hS.preimage (g m).continuous)).mp (hg m)
    ext x
    rw [support_comap]
    change g m x ∈ (J.support : Set Y) ↔ x ∈ (Set.univ : Set X)
    rw [hs]
    exact ⟨fun _ ↦ Set.mem_univ _, fun hx ↦ hm hx⟩
  have hker (m : ι) : T ≤ (q m).ker := by
    rw [← map_bot]
    apply le_map_iff_comap_le.mpr
    have hq : q m ≫ f = q m ≫ g m := hfg m
    rw [show T = J.comap f from rfl, ← comap_comp, hq, comap_comp, hbot, comap_bot]
  let U : X.affineOpens := ⟨⊤, isAffineOpen_top X⟩
  have hzero : T = ⊥ := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    apply le_antisymm ?_ bot_le
    intro a ha
    have heq : (Scheme.ΓSpecIso (.of R)).hom a = 0 := by
      have hmem : (Scheme.ΓSpecIso (.of R)).hom a ∈ ⨅ m, I m := by
        apply Ideal.mem_iInf.mpr
        intro m
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        have hka : (q m).appTop a = 0 :=
          (q m).ideal_ker_le U (hker m U ha)
        calc
          _ = (Scheme.ΓSpecIso (.of (R ⧸ I m))).hom ((q m).appTop a) :=
            (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality
              (CommRingCat.ofHom (Ideal.Quotient.mk (I m)))) a).symm
          _ = 0 := by rw [hka, map_zero]
      exact Ideal.mem_bot.mp (hI ▸ hmem)
    apply Ideal.mem_bot.mpr
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).1
    rwa [map_zero]
  have he : T.support = ⊤ := by rw [hzero, support_bot]
  refine Set.range_subset_iff.mpr fun x ↦ ?_
  have hx : x ∈ T.support := he.symm ▸ (Set.mem_univ x)
  rw [show T = J.comap f from rfl, support_comap] at hx
  change f x ∈ (J.support : Set Y) at hx
  rwa [hs] at hx

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory
variable (p : ℕ) [Fact p.Prime]

/-- Every nonzero element of the valuation ring has finite order at `p`. -/
theorem iInf_span_padicComplexInt_pow :
    (⨅ m : ℕ, Ideal.span {(p : PadicComplexInt p) ^ m}) = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [Ideal.mem_bot]
  apply Subtype.ext
  change (x : ℂ_[p]) = 0
  by_contra hn
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hn)
    (MetroLevels.norm_prime_lt_one (p := p))
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_iInf.mp hx m)
  have he : (x : ℂ_[p]) = (p : ℂ_[p]) ^ m * y := by
    simpa using congrArg (algebraMap (PadicComplexInt p) ℂ_[p]) hy
  rw [he, norm_mul, norm_pow] at hm
  exact hm.not_ge (mul_le_of_le_one_right (by positivity) (MetroLevels.norm_coe_le_one y))

variable {k : Type} [Field k] [Algebra k ℂ_[p]] {A : SAV.AbVar k}

/-- Closed subsets of the generic fibre are closed under convergence of points
modulo all powers of `p`, as used in the proof of Lemma 2.5 in §2. -/
theorem image_mem_of_forall_reductionMod
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
    (hW : (PadicComplexInt p).comap (algebraMap k ℂ_[p]) =
      placeSubring p (algebraMap k ℂ_[p]))
    (S : Set A.sch.left) (hS : IsClosed S) (y : A.Point ℂ_[p])
    (hy : ∀ m : ℕ, ∃ x : A.Point ℂ_[p], AV.image x ∈ S ∧
      𝒜.reductionMod hW (Ideal.span {(p : PadicComplexInt p) ^ m}) x =
        𝒜.reductionMod hW (Ideal.span {(p : PadicComplexInt p) ^ m}) y) :
    AV.image y ∈ S := by
  obtain ⟨T, hT, rfl⟩ := 𝒜.exists_closed_preimage_genericInclusion S hS
  choose x hx he using hy
  let W := PadicComplexInt p
  let f (z : A.Point ℂ_[p]) : Spec (.of W) ⟶ 𝒜.sch.left :=
    (Additive.toMul ((𝒜.integralPointEquiv hW).symm
      (𝒜.genericPoint z))).left
  let I (m : ℕ) := Ideal.span {(p : PadicComplexInt p) ^ m}
  have hfg (m : ℕ) : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I m))) ≫ f y =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I m))) ≫ f (x m) :=
    congrArg (fun z ↦ (Additive.toMul z).left) (he m).symm
  let t := (default : PrimeSpectrum ℂ_[p])
  have ht : Spec.map (CommRingCat.ofHom (algebraMap W ℂ_[p])) t =
      genericPoint (Spec (.of W)) := by
    rw [genericPoint_eq_bot_of_affine]
    have ht' : t = ⊥ := Subsingleton.elim _ _
    rw [ht']
    apply PrimeSpectrum.ext
    exact (RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective
  have hf (z : A.Point ℂ_[p]) :
      f z (genericPoint (Spec (.of W))) = 𝒜.genericInclusion (AV.image z) := by
    rw [← ht]
    exact 𝒜.extend_spec_apply hW z t
  change 𝒜.genericInclusion (AV.image y) ∈ T
  rw [← hf]
  refine range_subset_of_forall_quotient_eq hT (f y) I (iInf_span_padicComplexInt_pow p)
    (fun m ↦ f (x m)) hfg (fun m ↦ ?_) ⟨_, rfl⟩
  rw [hf]
  exact hx m

end SectionConjecture.LocalCover
