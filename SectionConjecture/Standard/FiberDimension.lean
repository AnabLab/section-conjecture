import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.KrullDimension.FiniteType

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
(`exists_isOpen_topologicalKrullDim_fiber_eq`, Hartshorne II, Ex. 3.22 (c)).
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

/-- **Standard result.** Lower bound for the dimension of the fibers: R. Hartshorne,
*Algebraic Geometry*, GTM 52, Chapter II, Exercise 3.22 (b).

Let `X` and `Y` be schemes locally of finite type over a field `K`, let `f : X ⟶ Y` be a
morphism over `K`, let `Z ⊆ X` be closed and irreducible, and let `n` be the relative
dimension: `dim Z = n + dim (closure (f '' Z))`. Then for every `y : Y`, every irreducible
component of the fiber `Z ∩ f ⁻¹' {y}` has dimension at least `n`. (With reduced structures
this is Hartshorne's statement for the dominant morphism `Z → closure (f '' Z)` of integral
schemes; the scheme-theoretic fiber over `y` is homeomorphic to `Z ∩ f ⁻¹' {y}`.)

Searched Mathlib and TauCeti as for `exists_fiber_dimension`; nothing bounds fiber dimensions
from below. This needs further decomposition. -/
theorem le_topologicalKrullDim_of_mem_irreducibleComponents_fiber {K : Type u} [Field K]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [LocallyOfFiniteType q] (f : X ⟶ Y) (hf : f ≫ q = p) {Z : Set X} (hZ : IsClosed Z)
    (hi : IsIrreducible Z) {n : ℕ}
    (hn : topologicalKrullDim Z = n + topologicalKrullDim (closure (f '' Z))) (y : Y)
    {C : Set ↥(Z ∩ f ⁻¹' {y})} (hC : C ∈ irreducibleComponents ↥(Z ∩ f ⁻¹' {y})) :
    (n : WithBot ℕ∞) ≤ topologicalKrullDim C := by
  sorry

/-- **Standard result.** Generic dimension of the fibers: R. Hartshorne, *Algebraic Geometry*,
GTM 52, Chapter II, Exercise 3.22 (c); see also EGA IV₃, Corollaire 13.1.3.

Let `X` and `Y` be schemes locally of finite type over a field `K`, let `f : X ⟶ Y` be a
morphism over `K`, let `Z ⊆ X` be closed and irreducible, and let `n` be the relative
dimension: `dim Z = n + dim (closure (f '' Z))`. Then there is an open `U ⊆ X` meeting `Z`
(so `U ∩ Z` is dense in `Z`) such that `(U ∩ Z) ∩ f ⁻¹' {y}` has dimension exactly `n` for
every `y ∈ f '' (U ∩ Z)`. (With reduced structures this is Hartshorne's statement for the
dominant morphism `Z → closure (f '' Z)` of integral schemes.)

Searched Mathlib and TauCeti as for `exists_fiber_dimension`: TauCeti's
`topologicalKrullDim_le_add_of_relativeDimensionLE` goes the other way, bounding the source by
the fibers. This needs further decomposition. -/
theorem exists_isOpen_topologicalKrullDim_fiber_eq {K : Type u} [Field K] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    [LocallyOfFiniteType q] (f : X ⟶ Y) (hf : f ≫ q = p) {Z : Set X} (hZ : IsClosed Z)
    (hi : IsIrreducible Z) {n : ℕ}
    (hn : topologicalKrullDim Z = n + topologicalKrullDim (closure (f '' Z))) :
    ∃ U : Set X, IsOpen U ∧ (U ∩ Z).Nonempty ∧
      ∀ y ∈ f '' (U ∩ Z), topologicalKrullDim ↥(U ∩ Z ∩ f ⁻¹' {y}) = n := by
  sorry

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
This needs further decomposition. -/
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
