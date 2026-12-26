import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.KrullDimension.FiniteType
import SectionConjecture.Standard.FiberDimension.Affine

/-!
# The dimension of the fibers of a morphism

The fiber dimension theorem for a morphism of schemes locally of finite type over a field,
restricted to an irreducible closed subset of the source. It is used in §2 of *The Abelian
Zilber–Pink Conjecture* (24 September 2026, `02-sequences.tex`, lines 284–298) for the local
fiber bounds of the prefix projections.

`exists_fiber_dimension` is assembled from three standard results: the dimension of the closed
image does not exceed that of the source (`topologicalKrullDim_closure_image_le`), every
irreducible component of a fiber has dimension at least the relative dimension
(`le_topologicalKrullDim_of_mem_irreducibleComponents_fiber`, Hartshorne II, Ex. 3.22 (b)), and
the fibers over a nonempty open subset have exactly that dimension
(`exists_isOpen_topologicalKrullDim_fiber_eq`, Hartshorne II, Ex. 3.22 (c)). The last two are
read off their affine cases in charts.
-/

open CategoryTheory AlgebraicGeometry Topology

namespace SectionConjecture.Standard

universe u

/-- An irreducible closed subset of a scheme locally of finite type over a field has finite
dimension: it has the dimension of its trace on an affine chart `Spec R`, and `R` is a finitely
generated algebra over the field. -/
theorem exists_nat_topologicalKrullDim_eq {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] {Z : Set X} (hZ : IsClosed Z)
    (hi : IsIrreducible Z) : ∃ d : ℕ, topologicalKrullDim Z = d := by
  obtain ⟨z, hz⟩ := hi.nonempty
  obtain ⟨R, g, _, ⟨r, hr⟩, -⟩ :=
    X.exists_affine_mem_range_and_range_subset (x := z) (U := ⊤) (by simp)
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = g ≫ p := ⟨_, Spec.map_preimage _⟩
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType K R :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := φ)).mp (hφ ▸ inferInstance)
  have : Nontrivial R := (PrimeSpectrum.nonempty_iff_nontrivial).mp ⟨r⟩
  have : FiniteRingKrullDim R := TauCeti.finiteRingKrullDim_of_finiteType K R
  have hle : topologicalKrullDim Z ≤ ringKrullDim R := by
    rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType p hi hZ
      g.isOpenEmbedding.isOpen_range ⟨z, hz, r, hr⟩,
      ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (IsEmbedding.inclusion Set.inter_subset_right).isInducing.topologicalKrullDim_le.trans
      g.isOpenEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq.symm.le
  have h0 : 0 ≤ topologicalKrullDim Z := by
    have : IrreducibleSpace Z := isIrreducible_iff_irreducibleSpace.mp hi
    exact Order.krullDim_nonneg_iff.mpr
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ Z, isClosed_univ⟩⟩
  have hR := ringKrullDim_lt_top (R := R)
  generalize topologicalKrullDim Z = x at hle h0 ⊢
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd (hle.trans_lt hR) (by simp)
    | coe d => exact ⟨d, rfl⟩

/-- An injective map of finitely generated domains over a field `K` cannot raise the Krull
dimension: for a `K`-algebra map `φ : R → S` of finitely generated algebras and a prime `P` of `S`,
`R ⧸ φ⁻¹ P` embeds in `S ⧸ P`, and both dimensions are transcendence degrees over `K`. -/
theorem ringKrullDim_quotient_comap_le {K R S : Type u} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    (φ : R →ₐ[K] S) (P : Ideal S) [P.IsPrime] :
    ringKrullDim (R ⧸ P.comap φ) ≤ ringKrullDim (S ⧸ P) := by
  have hinj : Function.Injective (Ideal.quotientMapₐ P φ le_rfl) := Ideal.quotientMap_injective
  have : (P.comap φ).IsPrime := Ideal.comap_isPrime φ P
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg K, TauCeti.ringKrullDim_eq_toNat_trdeg K]
  exact_mod_cast Cardinal.toNat_le_toNat (trdeg_le_of_injective _ hinj)
    trdeg_lt_aleph0_of_finiteType

/-- In spectra of finitely generated algebras over a field, the closure of the image of an
irreducible closed subset under the map induced by a `K`-algebra map has dimension at most that of
the subset. -/
theorem topologicalKrullDim_closure_image_comap_le {K R S : Type u} [Field K] [CommRing R]
    [CommRing S] [Algebra K R] [Algebra K S] [Algebra.FiniteType K R] [Algebra.FiniteType K S]
    (φ : R →ₐ[K] S) {Z : Set (PrimeSpectrum S)} (hZ : IsClosed Z) (hi : IsIrreducible Z) :
    topologicalKrullDim (closure (PrimeSpectrum.comap φ.toRingHom '' Z)) ≤
      topologicalKrullDim Z := by
  set P := PrimeSpectrum.vanishingIdeal Z
  have : P.IsPrime := PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hi
  have hZP : PrimeSpectrum.zeroLocus (P : Set S) = Z :=
    (PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure Z).trans hZ.closure_eq
  rw [← hZP, PrimeSpectrum.closure_image_comap_zeroLocus, Ideal.topologicalKrullDim_zeroLocus,
    Ideal.topologicalKrullDim_zeroLocus]
  exact ringKrullDim_quotient_comap_le φ P

/-- **Standard result.** The closure of the image of an irreducible closed subset under a
morphism of schemes locally of finite type over a field has dimension at most that of the
subset. With their reduced structures, `Z` and `W = closure (f '' Z)` are integral and
`Z → W` is dominant, so the function field of `W` embeds in that of `Z` over `K`; the
dimension of each is the transcendence degree of its function field over `K`
(R. Hartshorne, *Algebraic Geometry*, GTM 52, Chapter II, Exercise 3.20 (b)). This is the
inequality `e = dim X - dim Y ≥ 0` implicit in Exercise II.3.22 (b).

Searched Mathlib and TauCeti for the comparison of dimensions along dominant morphisms:
TauCeti has `topologicalKrullDim_eq_toNat_trdeg_functionField` (the case of one integral
scheme), but nothing for a morphism. -/
theorem topologicalKrullDim_closure_image_le {K : Type u} [Field K] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [LocallyOfFiniteType q] (f : X ⟶ Y) (hf : f ≫ q = p) {Z : Set X} (hZ : IsClosed Z)
    (hi : IsIrreducible Z) :
    topologicalKrullDim (closure (f '' Z)) ≤ topologicalKrullDim Z := by
  -- Pass to affine charts `Spec S` of `X` meeting `Z` and `Spec R` of `Y` containing its image;
  -- both dimensions can be read off there.
  obtain ⟨z, hz⟩ := hi.nonempty
  obtain ⟨R, g, _, ⟨r, hr⟩, -⟩ :=
    Y.exists_affine_mem_range_and_range_subset (x := f z) (U := ⊤) (by simp)
  obtain ⟨S, h, _, ⟨s, hs⟩, hsub⟩ :=
    X.exists_affine_mem_range_and_range_subset (x := z) (U := f ⁻¹ᵁ g.opensRange)
      (show f z ∈ Set.range g from ⟨r, hr⟩)
  have hsub' : Set.range (h ≫ f) ⊆ Set.range g := by
    rintro _ ⟨t, rfl⟩
    exact hsub ⟨t, rfl⟩
  set ψ := IsOpenImmersion.lift g (h ≫ f) hsub'
  have hψg : ψ ≫ g = h ≫ f := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = ψ := ⟨_, Spec.map_preimage _⟩
  obtain ⟨αR, hαR⟩ : ∃ α, Spec.map α = g ≫ q := ⟨_, Spec.map_preimage _⟩
  obtain ⟨αS, hαS⟩ : ∃ α, Spec.map α = h ≫ p := ⟨_, Spec.map_preimage _⟩
  have hcomp : αR ≫ φ = αS := Spec.map_injective (by
    rw [Spec.map_comp, hφ, hαR, hαS, ← hf, ← Category.assoc, hψg, Category.assoc])
  let := αR.hom.toAlgebra
  let := αS.hom.toAlgebra
  have : Algebra.FiniteType K R :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := αR)).mp (hαR ▸ inferInstance)
  have : Algebra.FiniteType K S :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := αS)).mp (hαS ▸ inferInstance)
  let φₐ : R →ₐ[K] S :=
    { φ.hom with commutes' := fun k => congrArg (fun F => CommRingCat.Hom.hom F k) hcomp }
  set Z' : Set (Spec S) := h ⁻¹' Z
  have hzh : (Z ∩ Set.range h).Nonempty := ⟨z, hz, s, hs⟩
  have hZ'c : IsClosed Z' := hZ.preimage h.continuous
  have hZ'i : IsIrreducible Z' := hi.preimage h.isOpenEmbedding hzh
  set W := closure (f '' Z)
  have hW : IsIrreducible W := (hi.image f f.continuous.continuousOn).closure
  have h1 : W = closure (g '' (ψ '' Z')) := by
    have himg : g '' (ψ '' Z') = f '' (Z ∩ Set.range h) := by
      rw [← Set.image_preimage_eq_inter_range, Set.image_image, Set.image_image]
      refine Set.image_congr fun x _ => ?_
      rw [← Scheme.Hom.comp_apply, hψg, Scheme.Hom.comp_apply]
    rw [himg]
    apply subset_antisymm
    · refine closure_minimal ?_ isClosed_closure
      exact (Set.image_mono (subset_closure_inter_of_isPreirreducible_of_isOpen hi.2
        h.isOpenEmbedding.isOpen_range hzh)).trans (image_closure_subset_closure_image f.continuous)
    · exact closure_mono (Set.image_mono Set.inter_subset_left)
  have hWeq : g ⁻¹' W = closure (ψ '' Z') := by
    rw [h1, ← g.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
  rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType p hi hZ
      h.isOpenEmbedding.isOpen_range hzh,
    ← h.isOpenEmbedding.isEmbedding.topologicalKrullDim_preimage,
    ← TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType q hW
      isClosed_closure g.isOpenEmbedding.isOpen_range ⟨f z, subset_closure ⟨z, hz, rfl⟩, r, hr⟩,
    ← g.isOpenEmbedding.isEmbedding.topologicalKrullDim_preimage, hWeq, ← hφ]
  exact topologicalKrullDim_closure_image_comap_le φₐ hZ'c hZ'i

set_option backward.isDefEq.respectTransparency.types false in
/-- In a fiber `f ⁻¹' {y}` of a morphism locally of finite type, a nonempty open part of an
irreducible subset `T` that is closed in the fiber has the dimension of `T`: the fiber is the
scheme-theoretic fiber, which is locally of finite type over the residue field at `y`. -/
theorem topologicalKrullDim_inter_eq_of_subset_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (y : Y) {T U : Set X} (hTy : T ⊆ f ⁻¹' {y}) (hT : IsIrreducible T)
    (hTc : IsClosed ((↑) ⁻¹' T : Set ↥(f ⁻¹' {y}))) (hU : IsOpen U) (hTU : (T ∩ U).Nonempty) :
    topologicalKrullDim ↥(T ∩ U) = topologicalKrullDim T := by
  let g : f.fiber y ⟶ Spec (.of (Y.residueField y)) := f.fiberToSpecResidueField y
  have : LocallyOfFiniteType g := MorphismProperty.pullback_snd _ _ inferInstance
  have hi : IsEmbedding (f.fiberι y) := (f.fiberι y).isEmbedding
  have hTr : T ⊆ Set.range (f.fiberι y) := f.range_fiberι y ▸ hTy
  have hTUr : T ∩ U ⊆ Set.range (f.fiberι y) := Set.inter_subset_left.trans hTr
  have hc : IsClosed (f.fiberι y ⁻¹' T) := hTc.preimage (f.fiberHomeo y).continuous
  have hirr : IsIrreducible (f.fiberι y ⁻¹' T) := by
    rw [isIrreducible_iff_irreducibleSpace] at hT ⊢
    exact (hi.homeomorphOfSubsetRange hTr).irreducibleSpace_iff.mpr hT
  obtain ⟨_, hxT, hxU⟩ := hTU
  obtain ⟨x, rfl⟩ := hTr hxT
  rw [← (hi.homeomorphOfSubsetRange hTr).isHomeomorph.topologicalKrullDim_eq,
    ← (hi.homeomorphOfSubsetRange hTUr).isHomeomorph.topologicalKrullDim_eq, Set.preimage_inter]
  exact TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType g hirr hc
    (hU.preimage (f.fiberι y).continuous) ⟨x, hxT, hxU⟩

/-- Affine charts `Spec S ⟶ X` and `Spec R ⟶ Y` adapted to `f` around a point `x` of an
irreducible closed subset `Z`: the trace of `Z` on `Spec S` and the closure of its image in
`Spec R` have the dimensions of `Z` and of the closure of `f '' Z`. -/
theorem exists_affine_charts {K : Type u} [Field K] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [LocallyOfFiniteType q] (f : X ⟶ Y) (hf : f ≫ q = p) {Z : Set X} (hZ : IsClosed Z)
    (hi : IsIrreducible Z) {x : X} (hx : x ∈ Z) :
    ∃ (R S : CommRingCat.{u}) (_ : Algebra K R) (_ : Algebra K S) (_ : Algebra.FiniteType K R)
      (_ : Algebra.FiniteType K S) (g : Spec R ⟶ Y) (h : Spec S ⟶ X) (_ : IsOpenImmersion g)
      (_ : IsOpenImmersion h) (φ : R →ₐ[K] S),
      h ≫ f = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ g ∧ x ∈ Set.range h ∧
      topologicalKrullDim ↥(h ⁻¹' Z) = topologicalKrullDim Z ∧
      topologicalKrullDim ↥(closure (PrimeSpectrum.comap φ.toRingHom '' (h ⁻¹' Z))) =
        topologicalKrullDim ↥(closure (f '' Z)) := by
  obtain ⟨R, g, _, ⟨r, hr⟩, -⟩ :=
    Y.exists_affine_mem_range_and_range_subset (x := f x) (U := ⊤) (by simp)
  obtain ⟨S, h, _, ⟨s, hs⟩, hsub⟩ :=
    X.exists_affine_mem_range_and_range_subset (x := x) (U := f ⁻¹ᵁ g.opensRange)
      (show f x ∈ Set.range g from ⟨r, hr⟩)
  have hsub' : Set.range (h ≫ f) ⊆ Set.range g := by
    rintro _ ⟨t, rfl⟩
    exact hsub ⟨t, rfl⟩
  set ψ := IsOpenImmersion.lift g (h ≫ f) hsub'
  have hψg : ψ ≫ g = h ≫ f := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = ψ := ⟨_, Spec.map_preimage _⟩
  obtain ⟨αR, hαR⟩ : ∃ α, Spec.map α = g ≫ q := ⟨_, Spec.map_preimage _⟩
  obtain ⟨αS, hαS⟩ : ∃ α, Spec.map α = h ≫ p := ⟨_, Spec.map_preimage _⟩
  have hcomp : αR ≫ φ = αS := Spec.map_injective (by
    rw [Spec.map_comp, hφ, hαR, hαS, ← hf, ← Category.assoc, hψg, Category.assoc])
  let := αR.hom.toAlgebra
  let := αS.hom.toAlgebra
  have : Algebra.FiniteType K R :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := αR)).mp (hαR ▸ inferInstance)
  have : Algebra.FiniteType K S :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType) (φ := αS)).mp (hαS ▸ inferInstance)
  let φₐ : R →ₐ[K] S :=
    { φ.hom with commutes' := fun k => congrArg (fun F => CommRingCat.Hom.hom F k) hcomp }
  have hzh : (Z ∩ Set.range h).Nonempty := ⟨x, hx, s, hs⟩
  set W := closure (f '' Z)
  have hW : IsIrreducible W := (hi.image f f.continuous.continuousOn).closure
  have hWeq : g ⁻¹' W = closure (ψ '' (h ⁻¹' Z)) := by
    have himg : g '' (ψ '' (h ⁻¹' Z)) = f '' (Z ∩ Set.range h) := by
      rw [← Set.image_preimage_eq_inter_range, Set.image_image, Set.image_image]
      refine Set.image_congr fun x _ => ?_
      rw [← Scheme.Hom.comp_apply, hψg, Scheme.Hom.comp_apply]
    have h1 : W = closure (g '' (ψ '' (h ⁻¹' Z))) := by
      rw [himg]
      apply subset_antisymm
      · refine closure_minimal ?_ isClosed_closure
        exact (Set.image_mono (subset_closure_inter_of_isPreirreducible_of_isOpen hi.2
          h.isOpenEmbedding.isOpen_range hzh)).trans
          (image_closure_subset_closure_image f.continuous)
      · exact closure_mono (Set.image_mono Set.inter_subset_left)
    rw [h1, ← g.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image]
  refine ⟨R, S, _, _, inferInstance, inferInstance, g, h, inferInstance, inferInstance, φₐ, ?_,
    ⟨s, hs⟩, ?_, ?_⟩
  · rw [← hψg, ← hφ]
    rfl
  · rw [h.isOpenEmbedding.isEmbedding.topologicalKrullDim_preimage,
      TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType p hi hZ
        h.isOpenEmbedding.isOpen_range hzh]
  · change topologicalKrullDim ↥(closure (Spec.map φ '' (h ⁻¹' Z))) = _
    rw [hφ, ← hWeq, g.isOpenEmbedding.isEmbedding.topologicalKrullDim_preimage,
      TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType q hW
        isClosed_closure g.isOpenEmbedding.isOpen_range
        ⟨f x, subset_closure ⟨x, hx, rfl⟩, r, hr⟩]

/-- **Standard result.** Lower bound for the dimension of the fibers, affine case:
R. Hartshorne, *Algebraic Geometry*, GTM 52, Chapter II, Exercise 3.22 (b), for affine
varieties.

Let `φ : R → S` be a map of finitely generated algebras over a field `K`, let
`Z ⊆ Spec S` be closed and irreducible, and let `n` be the relative dimension:
`dim Z = n + dim (closure (φ* '' Z))`. Then for every prime `y` of `R`, every irreducible
component of the fiber `Z ∩ φ* ⁻¹' {y}` has dimension at least `n`. Writing `Z = V(P)`, this is
Hartshorne's statement for the injective map of domains `R ⧸ φ⁻¹ P → S ⧸ P`. If `Q` is the
generic point of the component, then `Q` is minimal over the extension of `y`, so
`ht Q ≤ ht y` in these domains, and the component has the dimension
`dim S ⧸ Q - dim R ⧸ y` of the generic fiber of `R ⧸ y → S ⧸ Q`.

Searched Mathlib and TauCeti: `Ideal.height_le_height_add_ringKrullDim_fiber` bounds heights
from above by the fiber, and nothing bounds the dimension of a fiber from below.

Proof: from `le_ringKrullDim_fiber_quotient` and `zeroLocusInterPreimageHomeomorphFiber`. -/
theorem le_topologicalKrullDim_of_mem_irreducibleComponents_fiber_comap {K R S : Type u}
    [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra.FiniteType K R]
    [Algebra.FiniteType K S] (φ : R →ₐ[K] S) {Z : Set (PrimeSpectrum S)} (hZ : IsClosed Z)
    (hi : IsIrreducible Z) {n : ℕ}
    (hn : topologicalKrullDim Z =
      n + topologicalKrullDim (closure (PrimeSpectrum.comap φ.toRingHom '' Z)))
    (y : PrimeSpectrum R) {C : Set ↥(Z ∩ PrimeSpectrum.comap φ.toRingHom ⁻¹' {y})}
    (hC : C ∈ irreducibleComponents ↥(Z ∩ PrimeSpectrum.comap φ.toRingHom ⁻¹' {y})) :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim C := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k ↦ (φ.commutes k).symm
  obtain ⟨P, hP, rfl⟩ : ∃ P : Ideal S, P.IsPrime ∧ Z = PrimeSpectrum.zeroLocus P :=
    ⟨PrimeSpectrum.vanishingIdeal Z, PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hi,
      ((PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure Z).trans hZ.closure_eq).symm⟩
  let h := zeroLocusInterPreimageHomeomorphFiber P y
  have hC' : h '' C ∈ irreducibleComponents (PrimeSpectrum (y.asIdeal.Fiber (S ⧸ P))) :=
    image_mem_irreducibleComponents_of_isPreirreducible_fiber h h.continuous h.isOpenMap
      (fun _ ↦ (Set.subsingleton_singleton.preimage h.injective).isPreirreducible)
      h.surjective hC
  rw [← PrimeSpectrum.zeroLocus_minimalPrimes] at hC'
  obtain ⟨q, hq, hqC⟩ := hC'
  rw [(h.image C).isHomeomorph.topologicalKrullDim_eq, ← hqC, Function.comp_apply,
    Ideal.topologicalKrullDim_zeroLocus]
  exact le_ringKrullDim_fiber_quotient K
    (ringKrullDim_quotient_eq_add_of_topologicalKrullDim_eq P hn) y.asIdeal hq

/-- **Standard result.** Upper bound for the dimension of the generic fibers, affine case:
R. Hartshorne, *Algebraic Geometry*, GTM 52, Chapter II, Exercise 3.22 (c), for affine
varieties; see also EGA IV₃, Corollaire 13.1.3.

Let `φ : R → S` be a map of finitely generated algebras over a field `K`, let
`Z ⊆ Spec S` be closed and irreducible, and let `n` be the relative dimension:
`dim Z = n + dim (closure (φ* '' Z))`. Then there is an open `U ⊆ Spec S` meeting `Z` such that
every fiber `U ∩ Z ∩ φ* ⁻¹' {y}` has dimension at most `n`. Writing `Z = V(P)`, this is
Hartshorne's statement for the injective map of domains `A = R ⧸ φ⁻¹ P → B = S ⧸ P`. Following
his hint, elements `t₁, …, tₙ` of `B` forming a transcendence basis of `Frac B` over `Frac A`
make `Spec B → Spec A[t₁, …, tₙ]` generically finite, so over some `D(a)` with `a ≠ 0` in `A`
the fibers are finite over affine `n`-spaces.

Searched Mathlib and TauCeti: TauCeti's `ringKrullDim_le_ringKrullDim_add_of_ringKrullDim_fiber_le`
bounds the source by the fibers, and Mathlib has Noether normalization over a field only.

Proof: from `exists_forall_ringKrullDim_fiber_le` and
`topologicalKrullDim_zeroLocus_inter_preimage`. -/
theorem exists_isOpen_topologicalKrullDim_fiber_comap_le {K R S : Type u}
    [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] [Algebra.FiniteType K R]
    [Algebra.FiniteType K S] (φ : R →ₐ[K] S) {Z : Set (PrimeSpectrum S)} (hZ : IsClosed Z)
    (hi : IsIrreducible Z) {n : ℕ}
    (hn : topologicalKrullDim Z =
      n + topologicalKrullDim (closure (PrimeSpectrum.comap φ.toRingHom '' Z))) :
    ∃ U : Set (PrimeSpectrum S), IsOpen U ∧ (U ∩ Z).Nonempty ∧ ∀ y : PrimeSpectrum R,
      topologicalKrullDim ↥(U ∩ Z ∩ PrimeSpectrum.comap φ.toRingHom ⁻¹' {y}) ≤ n := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k ↦ (φ.commutes k).symm
  obtain ⟨P, hP, rfl⟩ : ∃ P : Ideal S, P.IsPrime ∧ Z = PrimeSpectrum.zeroLocus P :=
    ⟨PrimeSpectrum.vanishingIdeal Z, PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp hi,
      ((PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure Z).trans hZ.closure_eq).symm⟩
  obtain ⟨f, hf, hfib⟩ := exists_forall_ringKrullDim_fiber_le K
    (ringKrullDim_quotient_eq_add_of_topologicalKrullDim_eq P hn)
  have hfP : algebraMap R S f ∉ P := fun h ↦
    hf (RingHom.mem_ker.mp (ker_algebraMap_quotient (R := R) P ▸ h))
  refine ⟨PrimeSpectrum.basicOpen (algebraMap R S f), PrimeSpectrum.isOpen_basicOpen,
    ⟨⟨P, hP⟩, hfP, fun _ h ↦ h⟩, fun y ↦ ?_⟩
  by_cases hy : f ∈ y.asIdeal
  · -- The open set misses the fiber over `y`.
    have : IsEmpty (TopologicalSpace.IrreducibleCloseds
        ↥((PrimeSpectrum.basicOpen (algebraMap R S f) : Set (PrimeSpectrum S)) ∩
          PrimeSpectrum.zeroLocus (P : Set S) ∩ PrimeSpectrum.comap φ.toRingHom ⁻¹' {y})) :=
      ⟨fun s ↦ s.isIrreducible.nonempty.elim fun x _ ↦ x.2.1.1 (by
        have : PrimeSpectrum.comap (algebraMap R S) x.1 = y := x.2.2
        rw [← this] at hy
        exact hy)⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot]
    exact bot_le
  · have hsub : (PrimeSpectrum.basicOpen (algebraMap R S f) : Set (PrimeSpectrum S)) ∩
        PrimeSpectrum.zeroLocus (P : Set S) ∩ PrimeSpectrum.comap φ.toRingHom ⁻¹' {y} ⊆
          PrimeSpectrum.zeroLocus (P : Set S) ∩ PrimeSpectrum.comap (algebraMap R S) ⁻¹' {y} :=
      fun _ hx ↦ ⟨hx.1.2, hx.2⟩
    calc _ ≤ topologicalKrullDim ↥(PrimeSpectrum.zeroLocus (P : Set S) ∩
          PrimeSpectrum.comap (algebraMap R S) ⁻¹' {y}) :=
          (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le
      _ = ringKrullDim (y.asIdeal.Fiber (S ⧸ P)) :=
          topologicalKrullDim_zeroLocus_inter_preimage P y
      _ ≤ n := hfib y.asIdeal hy

/-- The upper half of Hartshorne II, Exercise 3.22 (c): there is an open `U ⊆ X` meeting `Z`
such that every fiber `U ∩ Z ∩ f ⁻¹' {y}` has dimension at most the relative dimension `n`.
It is read off the affine case in charts around a point of `Z`. -/
theorem exists_isOpen_topologicalKrullDim_fiber_le {K : Type u} [Field K] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [LocallyOfFiniteType q] (f : X ⟶ Y) (hf : f ≫ q = p) {Z : Set X} (hZ : IsClosed Z)
    (hi : IsIrreducible Z) {n : ℕ}
    (hn : topologicalKrullDim Z = n + topologicalKrullDim (closure (f '' Z))) :
    ∃ U : Set X, IsOpen U ∧ (U ∩ Z).Nonempty ∧
      ∀ y : Y, topologicalKrullDim ↥(U ∩ Z ∩ f ⁻¹' {y}) ≤ n := by
  obtain ⟨x, hx⟩ := hi.nonempty
  obtain ⟨R, S, _, _, _, _, g, h, _, _, φ, hcomm, hxh, hdZ, hdW⟩ :=
    exists_affine_charts p q f hf hZ hi hx
  have hZ' : IsClosed (h ⁻¹' Z) := hZ.preimage h.continuous
  have hi' : IsIrreducible (h ⁻¹' Z) := hi.preimage h.isOpenEmbedding ⟨x, hx, hxh⟩
  obtain ⟨U', hU'o, ⟨u, huU, huZ⟩, hU'⟩ := exists_isOpen_topologicalKrullDim_fiber_comap_le φ hZ'
    hi' (n := n) (hdZ.trans (hn.trans (congrArg _ hdW.symm)))
  -- `f ∘ h = g ∘ φ*`, as maps of points.
  have hfh (t : Spec S) : f (h t) = g (Spec.map (CommRingCat.ofHom φ.toRingHom) t) := by
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
  refine ⟨h '' U', h.isOpenEmbedding.isOpenMap _ hU'o, ⟨h u, ⟨u, huU, rfl⟩, huZ⟩, fun y => ?_⟩
  set A := h '' U' ∩ Z ∩ f ⁻¹' {y}
  have hA : A ⊆ Set.range h := fun _ ⟨⟨⟨v, _, hv⟩, _⟩, _⟩ => ⟨v, hv⟩
  rw [← Set.inter_eq_left.mpr hA, ← h.isOpenEmbedding.isEmbedding.topologicalKrullDim_preimage]
  -- The trace of `A` on `Spec S` lies in one fiber of `φ*`.
  obtain ⟨y', hy'⟩ : ∃ y', h ⁻¹' A ⊆ U' ∩ h ⁻¹' Z ∩ PrimeSpectrum.comap φ.toRingHom ⁻¹' {y'} := by
    rcases (h ⁻¹' A).eq_empty_or_nonempty with he | ⟨v₀, hv₀⟩
    · exact ⟨PrimeSpectrum.comap φ.toRingHom u, he ▸ Set.empty_subset _⟩
    refine ⟨PrimeSpectrum.comap φ.toRingHom v₀, fun v ⟨⟨⟨w, hw, hwv⟩, hvZ⟩, hvy⟩ => ?_⟩
    rw [h.isOpenEmbedding.injective hwv] at hw
    refine ⟨⟨hw, hvZ⟩, Set.mem_singleton_iff.mpr (g.isOpenEmbedding.injective ?_)⟩
    exact (hfh v).symm.trans ((Set.mem_singleton_iff.mp hvy).trans
      ((Set.mem_singleton_iff.mp hv₀.2).symm.trans (hfh v₀)))
  exact ((IsEmbedding.inclusion hy').isInducing.topologicalKrullDim_le).trans (hU' y')

/-- **Standard result.** Lower bound for the dimension of the fibers: R. Hartshorne,
*Algebraic Geometry*, GTM 52, Chapter II, Exercise 3.22 (b).

Let `X` and `Y` be schemes locally of finite type over a field `K`, let `f : X ⟶ Y` be a
morphism over `K`, let `Z ⊆ X` be closed and irreducible, and let `n` be the relative
dimension: `dim Z = n + dim (closure (f '' Z))`. Then for every `y : Y`, every irreducible
component of the fiber `Z ∩ f ⁻¹' {y}` has dimension at least `n`. (With reduced structures
this is Hartshorne's statement for the dominant morphism `Z → closure (f '' Z)` of integral
schemes; the scheme-theoretic fiber over `y` is homeomorphic to `Z ∩ f ⁻¹' {y}`.)

It is read off the affine case
(`le_topologicalKrullDim_of_mem_irreducibleComponents_fiber_comap`) in charts around a point of
the component. -/
theorem le_topologicalKrullDim_of_mem_irreducibleComponents_fiber {K : Type u} [Field K]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [LocallyOfFiniteType q] (f : X ⟶ Y) (hf : f ≫ q = p) {Z : Set X} (hZ : IsClosed Z)
    (hi : IsIrreducible Z) {n : ℕ}
    (hn : topologicalKrullDim Z = n + topologicalKrullDim (closure (f '' Z))) (y : Y)
    {C : Set ↥(Z ∩ f ⁻¹' {y})} (hC : C ∈ irreducibleComponents ↥(Z ∩ f ⁻¹' {y})) :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim C := by
  -- Pass to affine charts around a point `c` of `C`.
  obtain ⟨c, hc⟩ := hC.1.nonempty
  obtain ⟨R, S, _, _, _, _, g, h, _, _, φ, hcomm, ⟨s, hs⟩, hdZ, hdW⟩ :=
    exists_affine_charts p q f hf hZ hi c.2.1
  have hZ' : IsClosed (h ⁻¹' Z) := hZ.preimage h.continuous
  have hi' : IsIrreducible (h ⁻¹' Z) := hi.preimage h.isOpenEmbedding ⟨c, c.2.1, s, hs⟩
  have hfh (t : Spec S) : f (h t) = g (Spec.map (CommRingCat.ofHom φ.toRingHom) t) := by
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
  set y' : PrimeSpectrum R := PrimeSpectrum.comap φ.toRingHom s
  have hy : g y' = y := (hfh s).symm.trans ((congrArg f hs).trans c.2.2)
  -- `h` embeds the fiber of `h ⁻¹' Z` over `y'` into the fiber of `Z` over `y`, as an open part.
  have hmem (t : ↥(h ⁻¹' Z ∩ PrimeSpectrum.comap φ.toRingHom ⁻¹' {y'})) :
      h t.1 ∈ Z ∩ f ⁻¹' {y} :=
    ⟨t.2.1, (hfh t.1).trans ((congrArg g (Set.mem_singleton_iff.mp t.2.2)).trans hy)⟩
  let e := Set.codRestrict (fun t : ↥(h ⁻¹' Z ∩ PrimeSpectrum.comap φ.toRingHom ⁻¹' {y'}) =>
    h t.1) _ hmem
  have he : IsEmbedding e :=
    (h.isOpenEmbedding.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ hmem
  have hrange : Set.range e = Subtype.val ⁻¹' Set.range h := by
    refine subset_antisymm (Set.range_subset_iff.mpr fun t => ⟨t.1, rfl⟩) ?_
    rintro w ⟨t, ht⟩
    refine ⟨⟨t, show h t ∈ Z from ht ▸ w.2.1, Set.mem_singleton_iff.mpr
      (g.isOpenEmbedding.injective ?_)⟩, Subtype.ext ht⟩
    exact (hfh t).symm.trans ((congrArg f ht).trans (w.2.2.trans hy.symm))
  have heo : IsOpenEmbedding e :=
    ⟨he, hrange ▸ h.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val⟩
  have hC' := preimage_mem_irreducibleComponents hC heo
    ⟨c, hc, hrange ▸ show c.1 ∈ Set.range h from ⟨s, hs⟩⟩
  calc (n : WithBot ℕ∞) ≤ topologicalKrullDim ↥(e ⁻¹' C) :=
        le_topologicalKrullDim_of_mem_irreducibleComponents_fiber_comap φ hZ' hi'
          (hdZ.trans (hn.trans (congrArg _ hdW.symm))) y' hC'
    _ = topologicalKrullDim ↥(C ∩ Set.range e) := he.topologicalKrullDim_preimage C
    _ ≤ topologicalKrullDim C :=
        (IsEmbedding.inclusion Set.inter_subset_left).isInducing.topologicalKrullDim_le

/-- **Standard result.** Generic dimension of the fibers: R. Hartshorne, *Algebraic Geometry*,
GTM 52, Chapter II, Exercise 3.22 (c); see also EGA IV₃, Corollaire 13.1.3.

Let `X` and `Y` be schemes locally of finite type over a field `K`, let `f : X ⟶ Y` be a
morphism over `K`, let `Z ⊆ X` be closed and irreducible, and let `n` be the relative
dimension: `dim Z = n + dim (closure (f '' Z))`. Then there is an open `U ⊆ X` meeting `Z`
(so `U ∩ Z` is dense in `Z`) such that `(U ∩ Z) ∩ f ⁻¹' {y}` has dimension exactly `n` for
every `y ∈ f '' (U ∩ Z)`. (With reduced structures this is Hartshorne's statement for the
dominant morphism `Z → closure (f '' Z)` of integral schemes.)

The upper bound is `exists_isOpen_topologicalKrullDim_fiber_le`. For the lower bound, the
irreducible component of the fiber of `Z` through a point of `U` has dimension at least `n` by
Exercise 3.22 (b), and so does its nonempty open part in `U`. -/
theorem exists_isOpen_topologicalKrullDim_fiber_eq {K : Type u} [Field K] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [LocallyOfFiniteType q] (f : X ⟶ Y) (hf : f ≫ q = p) {Z : Set X} (hZ : IsClosed Z)
    (hi : IsIrreducible Z) {n : ℕ}
    (hn : topologicalKrullDim Z = n + topologicalKrullDim (closure (f '' Z))) :
    ∃ U : Set X, IsOpen U ∧ (U ∩ Z).Nonempty ∧
      ∀ y ∈ f '' (U ∩ Z), topologicalKrullDim ↥(U ∩ Z ∩ f ⁻¹' {y}) = n := by
  have : LocallyOfFiniteType (f ≫ q) := hf ▸ inferInstance
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f q
  obtain ⟨U, hUo, hUZ, hU⟩ := exists_isOpen_topologicalKrullDim_fiber_le p q f hf hZ hi hn
  refine ⟨U, hUo, hUZ, fun y ⟨x, hx, hxy⟩ => le_antisymm (hU y) ?_⟩
  subst hxy
  -- The irreducible component `T` of the fiber of `Z` through `x` has dimension at least `n`,
  -- and so does its nonempty open part `T ∩ U`.
  let x' : ↥(Z ∩ f ⁻¹' {f x}) := ⟨x, hx.2, rfl⟩
  obtain ⟨u, hu, hxu⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible {x'} isIrreducible_singleton
  set T : Set X := Subtype.val '' u
  have hTy : T ⊆ f ⁻¹' {f x} := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2.2
  have hTc : IsClosed ((↑) ⁻¹' T : Set ↥(f ⁻¹' {f x})) := by
    obtain ⟨K, hK, hKu⟩ := isClosed_induced_iff.mp (isClosed_of_mem_irreducibleComponents u hu)
    convert (hK.inter hZ).preimage continuous_subtype_val using 1
    ext ⟨w, hw⟩
    constructor
    · rintro ⟨w', hw'u, hw'w⟩
      subst hw'w
      exact ⟨show w' ∈ Subtype.val ⁻¹' K from hKu ▸ hw'u, w'.2.1⟩
    · rintro ⟨hwK, hwZ⟩
      exact ⟨⟨w, hwZ, hw⟩, hKu ▸ hwK, rfl⟩
  have hTU : (T ∩ U).Nonempty := ⟨x, ⟨x', hxu rfl, rfl⟩, hx.1⟩
  have hsub : T ∩ U ⊆ U ∩ Z ∩ f ⁻¹' {f x} := by
    rintro _ ⟨⟨w, -, rfl⟩, hwU⟩
    exact ⟨⟨hwU, w.2.1⟩, w.2.2⟩
  calc (n : WithBot ℕ∞) ≤ topologicalKrullDim u :=
        le_topologicalKrullDim_of_mem_irreducibleComponents_fiber p q f hf hZ hi hn _ hu
    _ = topologicalKrullDim T :=
        (IsEmbedding.subtypeVal.homeomorphImage u).isHomeomorph.topologicalKrullDim_eq
    _ = topologicalKrullDim ↥(T ∩ U) :=
        (topologicalKrullDim_inter_eq_of_subset_fiber f (f x) hTy
          (hu.1.image _ continuous_subtype_val.continuousOn) hTc hUo hTU).symm
    _ ≤ topologicalKrullDim ↥(U ∩ Z ∩ f ⁻¹' {f x}) :=
        (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le

/-- **Standard result.** The fiber dimension theorem: R. Hartshorne, *Algebraic Geometry*,
GTM 52, Chapter II, Exercise 3.22 (b), (c); see also EGA IV₃, Corollaire 13.1.3
(Chevalley's semicontinuity of the fiber dimension).

Let `X` and `Y` be schemes locally of finite type over a field `K`, let `f : X ⟶ Y` be a
morphism over `K` and let `Z ⊆ X` be closed and irreducible. Put
`n = dim Z - dim (closure (f '' Z))`, a natural number. Every irreducible component of the
fiber of `Z` through a closed point has dimension at least `n` (part (b)). On a nonempty open
subset of `Z`, the local dimension of the fiber is at most `n`: every irreducible closed subset
of the fiber through the point has dimension at most `n` (part (c)). Dimensions are those of
the underlying topological spaces, and `Z` carries its reduced structure.

Searched Mathlib, TauCeti, openai/math and the other pinned dependencies for `fiber`, `fibre`,
`dimension`, `upperSemicontinuous`, `Chevalley`, `generic flatness` and `IsDominant`. TauCeti
has `RelativeDimensionLE` and `topologicalKrullDim_le_add_of_relativeDimensionLE`, the bound of
the dimension of the source by the dimension of the target plus a bound on all fibers; Mathlib
has Chevalley's theorem on constructible images. Neither gives the generic fiber dimension.
Proof: from `exists_isOpen_topologicalKrullDim_fiber_eq` and
`le_topologicalKrullDim_of_mem_irreducibleComponents_fiber`. -/
theorem exists_fiber_dimension {K : Type u} [Field K] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [LocallyOfFiniteType q] (f : X ⟶ Y) (hf : f ≫ q = p) {Z : Set X} (hZ : IsClosed Z)
    (hi : IsIrreducible Z) :
    ∃ n : ℕ, topologicalKrullDim Z = n + topologicalKrullDim (closure (f '' Z)) ∧
      (∀ x ∈ Z, IsClosed {x} → ∃ C ⊆ Z ∩ f ⁻¹' {f x}, IsClosed C ∧ IsIrreducible C ∧
        x ∈ C ∧ (n : WithBot ℕ∞) ≤ topologicalKrullDim C) ∧
      ∃ U : Set X, IsOpen U ∧ (U ∩ Z).Nonempty ∧ ∀ x ∈ U ∩ Z, ∀ C ⊆ Z ∩ f ⁻¹' {f x},
        IsClosed C → IsIrreducible C → x ∈ C → topologicalKrullDim C ≤ n := by
  have hW : IsIrreducible (closure (f '' Z)) := (hi.image f f.continuous.continuousOn).closure
  obtain ⟨dZ, hdZ⟩ := exists_nat_topologicalKrullDim_eq p hZ hi
  obtain ⟨dW, hdW⟩ := exists_nat_topologicalKrullDim_eq q isClosed_closure hW
  have hle : dW ≤ dZ := by
    have := topologicalKrullDim_closure_image_le p q f hf hZ hi
    rw [hdZ, hdW] at this
    exact_mod_cast this
  have hn : topologicalKrullDim Z = ((dZ - dW : ℕ) : WithBot ℕ∞) +
      topologicalKrullDim (closure (f '' Z)) := by
    rw [hdZ, hdW, ← Nat.cast_add, Nat.sub_add_cancel hle]
  refine ⟨dZ - dW, hn, fun x hx hxc => ?_, ?_⟩
  · -- The fiber through the closed point `x` is closed: `f x` is a closed point of `Y`.
    have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace q
    have : LocallyOfFiniteType (f ≫ q) := hf ▸ inferInstance
    have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f q
    have hy : IsClosed {f x} := f.closePoints_subset_preimage_closedPoints hxc
    have hS : IsClosed (Z ∩ f ⁻¹' {f x}) := hZ.inter (hy.preimage f.continuous)
    let x' : ↥(Z ∩ f ⁻¹' {f x}) := ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hxu⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible {x'} isIrreducible_singleton
    refine ⟨Subtype.val '' u, Subtype.coe_image_subset _ _,
      hS.isClosedMap_subtype_val _ (isClosed_of_mem_irreducibleComponents u hu),
      hu.1.image _ continuous_subtype_val.continuousOn, ⟨x', hxu rfl, rfl⟩, ?_⟩
    rw [← (IsEmbedding.subtypeVal.homeomorphImage u).isHomeomorph.topologicalKrullDim_eq]
    exact le_topologicalKrullDim_of_mem_irreducibleComponents_fiber p q f hf hZ hi hn _ hu
  · obtain ⟨U, hUo, hUZ, hU⟩ := exists_isOpen_topologicalKrullDim_fiber_eq p q f hf hZ hi hn
    refine ⟨U, hUo, hUZ, fun x (hx : x ∈ U ∩ Z) C hCS hCc hCi hxC => ?_⟩
    -- `C ∩ U` is a nonempty open part of `C`, and lies in the fiber of `U ∩ Z` through `x`.
    rw [← TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType p hCi
      hCc hUo ⟨x, hxC, hx.1⟩, ← hU (f x) ⟨x, hx, rfl⟩]
    have hsub : C ∩ U ⊆ U ∩ Z ∩ f ⁻¹' {f x} := fun c hc => ⟨⟨hc.2, (hCS hc.1).1⟩, (hCS hc.1).2⟩
    exact (IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le

end SectionConjecture.Standard
