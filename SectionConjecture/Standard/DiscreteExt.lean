import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.Topology.Algebra.OpenSubgroup
import SectionConjecture.Standard.InjectiveEffacement
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence

/-!
# Ext groups of discrete modules over a profinite group

For a topological group `G`, the discrete `G`-modules (abelian groups with a `G`-action in which
every point stabilizer is open) form an abelian category `DiscreteMod G`. It is the full
subcategory of `Rep ℤ G` on the smooth representations (`DiscreteMod.smooth`), which is closed
under subobjects, quotients and finite products, so Mathlib makes it abelian with kernels and
cokernels computed in `Rep ℤ G`. Its `Ext` groups are Mathlib's `Abelian.Ext`, defined through the
derived category. They are the groups `Ext^r_G(M, N)` of Milne, *Arithmetic Duality Theorems*,
Chapter I, §0.

With `Ext` taken from Mathlib, the following come with no further work:
* the long exact sequences in both variables (`Abelian.Ext.covariant_sequence_exact₁`, …,
  `Abelian.Ext.contravariant_sequence_exact₁`, …), with connecting maps the products with the
  class `ShortComplex.ShortExact.extClass` of a short exact sequence;
* the Yoneda product `Abelian.Ext.comp`, which for `M = ℤ` is Milne's pairing
  `Ext^r_G(M, N) × H^s(G, M) → H^{r+s}(G, N)`;
* the maps along exact functors (`Abelian.Ext.mapExactFunctor`), such as restriction along a
  continuous homomorphism (`DiscreteMod.res`), and the isomorphisms induced by adjunctions between
  exact functors (`CategoryTheory.Adjunction.extEquiv`).

What does not come for free is the comparison with continuous cochain cohomology,
`Extⁿ(ℤ, M) ≅ Hⁿ(G, M)`, for a profinite `G`. It is the standard result
`nonempty_extComparison` (with `ExtComparison` recording what the comparison respects), together
with its compatibility with restriction (`ExtComparison.iso_res`). The comparison
`Extⁿ_G(M, N) ≅ Extⁿ_G(ℤ, Hom(M, N))` for finite `M` and `#M`-divisible `N` (Milne, Example 0.8)
is left to the files that use it, where the compatibilities it must have are visible.

An alternative would define `Ext^r_G(M, N)`, for finite `M`, as the cohomology of the cone of
continuous cochains along the `ℤ`-free resolution `0 → I → ℤ[M] → M → 0`. The comparison with
`Hom(M, N)` would then be closer at hand, but the pairing and the sequences in the first variable
would be data to be built by hand before any statement could use them. Here they are part of
Mathlib, and the remaining comparisons are statements of standard results.

## Main definitions

* `DiscreteMod G`: the abelian category of discrete `G`-modules, with `HasExt`.
* `DiscreteMod.of G M`: a discrete `G`-module in Mathlib's unbundled classes, as an object;
  `DiscreteMod.ofHom`: an equivariant homomorphism as a morphism.
* `DiscreteMod.trivialZ G`: the trivial module `ℤ`, so that `Ext (trivialZ G) A n` is `Hⁿ(G, A)`.
* `DiscreteMod.res φ`: restriction along a continuous homomorphism, an exact functor.
* `DiscreteMod.shortComplexOf`: a short exact sequence of discrete modules
  (`TauCeti.ContCohomology.DiscreteShortExact`) as a short exact sequence of `DiscreteMod G`.
* `ExtComparison G`: a comparison of `Ext(ℤ, -)` with continuous cohomology.
-/

namespace SectionConjecture.Standard

open CategoryTheory Limits

universe u

variable (G : Type u) [Group G]

namespace DiscreteMod

variable {G}

/-- The stabilizer `{g | g • a = a}` of an element `a` of a representation, as a subgroup. -/
def stab (A : Rep.{u} ℤ G) (a : A.V) : Subgroup G where
  carrier := {g | A.ρ g a = a}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change A.ρ (g * h) a = a
    rw [Rep.ρ_mul, LinearMap.comp_apply, show A.ρ h a = a from hh, show A.ρ g a = a from hg]
  inv_mem' {g} hg := by
    have hg' : A.ρ g a = a := hg
    change A.ρ g⁻¹ a = a
    calc A.ρ g⁻¹ a = A.ρ g⁻¹ (A.ρ g a) := by rw [hg']
      _ = A.ρ (g⁻¹ * g) a := by rw [Rep.ρ_mul, LinearMap.comp_apply]
      _ = a := by rw [inv_mul_cancel, map_one]; rfl

lemma mem_stab {A : Rep.{u} ℤ G} {a : A.V} {g : G} : g ∈ stab A a ↔ A.ρ g a = a := Iff.rfl

lemma stab_le_of_hom {A B : Rep.{u} ℤ G} (f : A ⟶ B) (a : A.V) : stab A a ≤ stab B (f.hom a) := by
  intro g hg
  rw [mem_stab, ← Rep.hom_comm_apply, (mem_stab.mp hg)]

lemma stab_eq_of_injective {A B : Rep.{u} ℤ G} (f : A ⟶ B) (hf : Function.Injective f.hom)
    (a : A.V) : stab A a = stab B (f.hom a) := by
  refine le_antisymm (stab_le_of_hom f a) fun g hg ↦ ?_
  rw [mem_stab, ← Rep.hom_comm_apply] at hg
  exact hf hg

/-- An equivariant additive map is a morphism of representations over `ℤ`, whatever the `ℤ`-module
structures of the two representations are. -/
lemma exists_hom_eq {A B : Rep.{u} ℤ G} (F : A.V →+ B.V)
    (hF : ∀ (g : G) (a : A.V), F (A.ρ g a) = B.ρ g (F a)) :
    ∃ f : A ⟶ B, ∀ a, f.hom a = F a := by
  obtain @⟨V, _, mV, ρ⟩ := A
  obtain @⟨W, _, mW, σ⟩ := B
  obtain rfl : mV = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  obtain rfl : mW = AddCommGroup.toIntModule W := Subsingleton.elim _ _
  exact ⟨Rep.ofHom ⟨F.toIntLinearMap, fun g ↦ LinearMap.ext (hF g)⟩, fun _ ↦ rfl⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]

variable (G) in
/-- A representation of `G` over `ℤ` is *smooth* if every point stabilizer is open: these are the
discrete `G`-modules. -/
def smooth : ObjectProperty (Rep.{u} ℤ G) := fun A ↦ ∀ a : A.V, IsOpen (stab A a : Set G)

instance : (smooth G).IsClosedUnderSubobjects where
  prop_of_mono {A B} f hf hB a := by
    rw [stab_eq_of_injective f ((Rep.mono_iff_injective f).mp hf) a]
    exact hB _

instance : (smooth G).IsClosedUnderQuotients where
  prop_of_epi {A B} f hf hA b := by
    obtain ⟨a, rfl⟩ := (Rep.epi_iff_surjective f).mp hf b
    exact Subgroup.isOpen_mono (stab_le_of_hom f a) (hA a)

instance : (smooth G).ContainsZero where
  exists_zero := ⟨Rep.trivial ℤ G PUnit, (Rep.isZero_iff (k := ℤ) (G := G) _).mpr inferInstance,
    fun a ↦ by
      convert isOpen_univ
      ext g
      simp [mem_stab, Subsingleton.elim _ a]⟩

instance : (smooth G).IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro A ⟨p⟩
    let X := p.diag.obj ⟨WalkingPair.left⟩
    let Y := p.diag.obj ⟨WalkingPair.right⟩
    let φ : A ⟶ X ⊞ Y := biprod.lift (p.π.app _) (p.π.app _)
    have hφ : Mono φ := ⟨fun u v huv ↦ p.isLimit.hom_ext fun ⟨j⟩ ↦ by
      cases j
      · simpa [φ] using huv =≫ biprod.fst
      · simpa [φ] using huv =≫ biprod.snd⟩
    refine (smooth G).prop_of_mono φ fun x ↦ ?_
    have hx : ∀ x : (X ⊞ Y : Rep ℤ G).V,
        (biprod.inl : X ⟶ X ⊞ Y).hom ((biprod.fst : X ⊞ Y ⟶ X).hom x) +
          (biprod.inr : Y ⟶ X ⊞ Y).hom ((biprod.snd : X ⊞ Y ⟶ Y).hom x) = x := fun x ↦ by
      have h := congrArg (fun f : X ⊞ Y ⟶ X ⊞ Y ↦ f.hom x) (biprod.total (X := X) (Y := Y))
      simp only [Rep.add_hom, Rep.hom_comp, Rep.hom_id] at h
      exact h
    have hopen : IsOpen ((stab X ((biprod.fst : X ⊞ Y ⟶ X).hom x) ⊓
        stab Y ((biprod.snd : X ⊞ Y ⟶ Y).hom x) : Subgroup G) : Set G) := by
      rw [Subgroup.coe_inf]
      exact (p.prop_diag_obj ⟨WalkingPair.left⟩ _).inter (p.prop_diag_obj ⟨WalkingPair.right⟩ _)
    refine Subgroup.isOpen_mono (fun g hg ↦ ?_) hopen
    obtain ⟨h₁, h₂⟩ := Subgroup.mem_inf.mp hg
    rw [mem_stab] at h₁ h₂ ⊢
    calc (X ⊞ Y : Rep ℤ G).ρ g x
        = (X ⊞ Y : Rep ℤ G).ρ g ((biprod.inl : X ⟶ X ⊞ Y).hom ((biprod.fst : X ⊞ Y ⟶ X).hom x) +
          (biprod.inr : Y ⟶ X ⊞ Y).hom ((biprod.snd : X ⊞ Y ⟶ Y).hom x)) := by rw [hx x]
      _ = (biprod.inl : X ⟶ X ⊞ Y).hom (X.ρ g ((biprod.fst : X ⊞ Y ⟶ X).hom x)) +
          (biprod.inr : Y ⟶ X ⊞ Y).hom (Y.ρ g ((biprod.snd : X ⊞ Y ⟶ Y).hom x)) := by
        rw [map_add, Rep.hom_comm_apply, Rep.hom_comm_apply]
      _ = x := by rw [h₁, h₂, hx x]

instance : (smooth G).IsClosedUnderFiniteProducts := .mk'

/-- The inclusion of the smooth representations preserves finite limits. -/
instance : PreservesFiniteLimits (smooth G).ι :=
  have := (smooth G).preservesKernels_ι
  Functor.preservesFiniteLimits_of_preservesKernels _

/-- The inclusion of the smooth representations preserves finite colimits. -/
instance : PreservesFiniteColimits (smooth G).ι :=
  have := (smooth G).preservesCokernels_ι
  Functor.preservesFiniteColimits_of_preservesCokernels _

end DiscreteMod

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The category of discrete `G`-modules**: the representations of `G` on abelian groups in
which every point stabilizer is open, as a full subcategory of `Rep ℤ G`. It is abelian, with
kernels and cokernels computed in `Rep ℤ G`. -/
abbrev DiscreteMod : Type (u + 1) := (DiscreteMod.smooth G).FullSubcategory

/-- Ext groups in `DiscreteMod G`, through Mathlib's derived category. -/
instance : HasExt.{u + 1} (DiscreteMod G) := HasExt.standard _

namespace DiscreteMod

variable {G}

variable (G) in
/-- A discrete `G`-module, in Mathlib's unbundled classes, as an object of `DiscreteMod G`. -/
def of (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] : DiscreteMod G :=
  ⟨Rep.ofDistribMulAction ℤ G M, fun (m : M) ↦
    (isOpen_discrete ({m} : Set M)).preimage
      ((continuous_id.smul continuous_const : Continuous fun g : G ↦ g • m))⟩

/-- A `G`-equivariant homomorphism of discrete `G`-modules as a morphism of `DiscreteMod G`. -/
def ofHom {M N : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [AddCommGroup N] [TopologicalSpace N]
    [DiscreteTopology N] [DistribMulAction G N] [ContinuousSMul G N] (f : M →+[G] N) :
    of G M ⟶ of G N :=
  ObjectProperty.homMk (Rep.ofHom
    ⟨f.toAddMonoidHom.toIntLinearMap, fun g ↦ by ext m; exact map_smul f g m⟩)

omit [IsTopologicalGroup G] in
@[simp]
lemma ofHom_hom_hom_apply {M N : Type u} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] [AddCommGroup N]
    [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N] [ContinuousSMul G N]
    (f : M →+[G] N) (m : M) : (ofHom f).hom.hom m = f m := rfl

variable (G) in
/-- The trivial discrete `G`-module `ℤ`. -/
abbrev trivialZ : DiscreteMod G :=
  ⟨Rep.trivial ℤ G (ULift.{u} ℤ), fun a ↦ by
    convert isOpen_univ
    ext g
    simp [mem_stab]⟩

/-- The value at `1` of a morphism out of `ℤ`. -/
def evalOne {A : DiscreteMod G} (f : trivialZ G ⟶ A) : A.obj.V := f.hom.hom (ULift.up 1)

omit [IsTopologicalGroup G] in
lemma evalOne_invariant {A : DiscreteMod G} (f : trivialZ G ⟶ A) (g : G) :
    A.obj.ρ g (evalOne f) = evalOne f := by
  rw [evalOne, ← Rep.hom_comm_apply]
  rfl

section Res

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Restriction of a discrete `G`-module along a continuous homomorphism `H → G`. -/
def res (φ : H →ₜ* G) : DiscreteMod G ⥤ DiscreteMod H :=
  (smooth H).lift ((smooth G).ι ⋙ Rep.resFunctor (φ : H →* G)) fun A a ↦
    (A.property a).preimage φ.continuous_toFun

instance (φ : H →ₜ* G) : (res φ).Additive where
  map_add {X Y f g} := (smooth H).ι.map_injective (by
    change (Rep.resFunctor (k := ℤ) (φ : H →* G)).map ((smooth G).ι.map (f + g)) =
      (smooth H).ι.map ((res φ).map f + (res φ).map g)
    rw [Functor.map_add, Functor.map_add, Functor.map_add]
    rfl)

instance (φ : H →ₜ* G) : PreservesFiniteLimits (res φ) := by
  have : PreservesFiniteLimits (res φ ⋙ (smooth H).ι) :=
    inferInstanceAs (PreservesFiniteLimits ((smooth G).ι ⋙ Rep.resFunctor (φ : H →* G)))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (smooth H).ι

instance (φ : H →ₜ* G) : PreservesFiniteColimits (res φ) := by
  have : PreservesFiniteColimits (res φ ⋙ (smooth H).ι) :=
    inferInstanceAs (PreservesFiniteColimits ((smooth G).ι ⋙ Rep.resFunctor (φ : H →* G)))
  exact preservesFiniteColimits_of_reflects_of_preserves _ (smooth H).ι

/-- The restriction of `ℤ` is `ℤ`. -/
def resTrivialZIso (φ : H →ₜ* G) : (res φ).obj (trivialZ G) ≅ trivialZ H := Iso.refl _

/-- A *compatible pair*: an additive map `f : M → N` from a discrete `G`-module to a discrete
`H`-module with `f (φ h • m) = h • f m`, as a morphism `res φ (of G M) ⟶ of H N`. -/
def resOfHom (φ : H →ₜ* G) {M N : Type u} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] [AddCommGroup N]
    [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction H N] [ContinuousSMul H N]
    (f : M →+ N) (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    (res φ).obj (of G M) ⟶ of H N :=
  ObjectProperty.homMk (Rep.ofHom ⟨f.toIntLinearMap, fun h ↦ by ext m; exact hf h m⟩)

end Res

section ShortExact

open TauCeti.ContCohomology

variable {A B C : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] [AddCommGroup B] [TopologicalSpace B]
  [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B] [AddCommGroup C]
  [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C] [ContinuousSMul G C]

/-- The short complex `of A → of B → of C` of a short exact sequence of discrete `G`-modules. -/
def shortComplexOf (S : DiscreteShortExact G A B C) : ShortComplex (DiscreteMod G) :=
  ShortComplex.mk (ofHom { S.incl with map_smul' := S.incl_equivariant })
    (ofHom { S.proj with map_smul' := S.proj_equivariant }) (by
      refine (smooth G).ι.map_injective ?_
      ext a
      exact S.proj_incl a)

lemma shortExact_shortComplexOf (S : DiscreteShortExact G A B C) :
    (shortComplexOf S).ShortExact := by
  -- `forget₂ (Rep ℤ G) (ModuleCat ℤ)` does not elaborate over `ℤ` (the `Module ℤ` field of
  -- `Rep` is not the canonical instance), so the forgetful functor goes through `Action`.
  have hR : ((shortComplexOf S).map (smooth G).ι).Exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful _
      (Rep.RepToAction ℤ G ⋙ Action.forget (ModuleCat.{u} ℤ) G),
      ShortComplex.moduleCat_exact_iff]
    intro b hb
    obtain ⟨a, ha⟩ := (S.exact b).mp hb
    exact ⟨a, ha⟩
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact (ShortComplex.exact_map_iff_of_faithful _ (smooth G).ι).mp hR
  · exact (smooth G).ι.mono_of_mono_map ((Rep.mono_iff_injective _).mpr S.incl_injective)
  · exact (smooth G).ι.epi_of_epi_map ((Rep.epi_iff_surjective _).mpr S.proj_surjective)

end ShortExact

section Injective

variable [CompactSpace G]

/-- The module `C(G, D)` of locally constant maps from `G` to an injective abelian group `D` is an
injective object of the category of discrete `G`-modules. -/
instance (M : Type u) [AddCommGroup M] : Injective (of G (InjCoind G M)) where
  factors {X Y} g f _ := by
    have hf : Function.Injective f.hom.hom :=
      (Rep.mono_iff_injective _).mp (inferInstanceAs (Mono ((smooth G).ι.map f)))
    let act (A : Rep.{u} ℤ G) : DistribMulAction G A.V :=
      { smul := fun g a ↦ A.ρ g a
        one_smul := fun a ↦ by
          change A.ρ 1 a = a
          rw [map_one]; rfl
        mul_smul := fun g h a ↦ by
          change A.ρ (g * h) a = A.ρ g (A.ρ h a)
          rw [Rep.ρ_mul, LinearMap.comp_apply]
        smul_zero := fun g ↦ map_zero (A.ρ g)
        smul_add := fun g ↦ map_add (A.ρ g) }
    let : DistribMulAction G X.obj.V := act X.obj
    let : DistribMulAction G Y.obj.V := act Y.obj
    let : TopologicalSpace Y.obj.V := ⊥
    have : DiscreteTopology Y.obj.V := ⟨rfl⟩
    have : ContinuousSMul G Y.obj.V := continuousSMul_iff_stabilizer_isOpen.2 Y.property
    obtain ⟨F, hF, hFf⟩ := InjCoind.exists_extend (M := M) (ContinuousMonoidHom.id G)
      (AddMonoidHom.mk' (fun x ↦ f.hom.hom x) (map_add f.hom.hom)) hf
        (fun h a ↦ Rep.hom_comm_apply f.hom h a)
      (AddMonoidHom.mk' (fun x ↦ g.hom.hom x) (map_add g.hom.hom))
        (fun h a ↦ Rep.hom_comm_apply g.hom h a)
    obtain ⟨F', hF'⟩ := exists_hom_eq (A := Y.obj) (B := (of G (InjCoind G M)).obj) F hF
    refine ⟨ObjectProperty.homMk F', (smooth G).ι.map_injective (Rep.hom_ext ?_)⟩
    refine DFunLike.ext _ _ fun x ↦ ?_
    exact (hF' (f.hom.hom x)).trans (hFf x)

end Injective

end DiscreteMod

section Comparison

open TauCeti TauCeti.ContCohomology TauCeti.ContinuousCohomology Abelian

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **A comparison of `Ext` with continuous cohomology** for a profinite group `G`: additive
equivalences `Extⁿ(ℤ, M) ≃+ Hⁿ(G, M)` between the `Ext` groups of `DiscreteMod G` and the
continuous cochain cohomology `continuousCohomology n (ofDiscreteModule ℤ G M)` of the discrete
`G`-modules `M`, which

* in degree zero send a morphism `f : ℤ → M` to the class of the invariant `f 1` (`iso_mk₀`);
* commute with the maps induced by `G`-equivariant homomorphisms `M → N` (`iso_comp_mk₀`);
* carry the connecting map of `Ext` (the product with the class of a short exact sequence) to
  the connecting map `DiscreteShortExact.delta` of continuous cohomology (`iso_comp_extClass`).

These conditions determine the comparison, since `Ext(ℤ, -)` is a universal `δ`-functor; one
exists by `nonempty_extComparison`. -/
structure ExtComparison where
  /-- The identification `Extⁿ(ℤ, M) ≃+ Hⁿ(G, M)`. -/
  iso (n : ℕ) (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] :
    Ext (DiscreteMod.trivialZ G) (DiscreteMod.of G M) n ≃+
      continuousCohomology n (ofDiscreteModule ℤ G M)
  /-- In degree zero, a morphism `f : ℤ → M` goes to the class of the invariant `f 1`. -/
  iso_mk₀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
    (f : DiscreteMod.trivialZ G ⟶ DiscreteMod.of G M) :
    iso 0 M (Ext.mk₀ f) = degreeZeroClass (ofDiscreteModule ℤ G M) (DiscreteMod.evalOne f)
      (DiscreteMod.evalOne_invariant f)
  /-- Naturality in the coefficients. -/
  iso_comp_mk₀ (M N : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [AddCommGroup N] [TopologicalSpace N]
    [DiscreteTopology N] [DistribMulAction G N] [ContinuousSMul G N] (f : M →+[G] N) (n : ℕ)
    (e : Ext (DiscreteMod.trivialZ G) (DiscreteMod.of G M) n) :
    iso n N (e.comp (Ext.mk₀ (DiscreteMod.ofHom f)) (add_zero n)) =
      (coeffMap (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap
        fun g m ↦ map_smul f g m) n).hom (iso n M e)
  /-- Compatibility with the connecting maps. -/
  iso_comp_extClass (A B C : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] [AddCommGroup B] [TopologicalSpace B]
    [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B] [AddCommGroup C]
    [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C] [ContinuousSMul G C]
    (S : DiscreteShortExact G A B C) (n : ℕ)
    (e : Ext (DiscreteMod.trivialZ G) (DiscreteMod.of G C) n) :
    iso (n + 1) A (e.comp (DiscreteMod.shortExact_shortComplexOf S).extClass rfl) =
      (S.delta n).hom (iso n C e)

namespace ExtComparison

open DiscreteMod

-- The last universe `v` of `continuousCohomology.{0, u, v}`, `coeffMap` and `map` occurs only as
-- `max u v`, which unification cannot solve, so below it is given by hand.

section Abstract

variable {C D : Type*} [Category* C] [Abelian C] [HasExt.{u + 1} C] [Category* D] [Abelian D]
  [HasExt.{u + 1} D]

/-- Naturality of the connecting maps of `Ext(X, -)` in the short exact sequence. -/
private lemma comp_extClass_comp_mk₀ {X : C} {S T : ShortComplex C} (hS : S.ShortExact)
    (hT : T.ShortExact) (ψ : S ⟶ T) {n : ℕ} (e : Ext X S.X₃ n) :
    (e.comp hS.extClass rfl).comp (Ext.mk₀ ψ.τ₁) (add_zero (n + 1)) =
      (e.comp (Ext.mk₀ ψ.τ₃) (add_zero n)).comp hT.extClass rfl := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    hS.extClass_naturality hT ψ]

/-- Naturality of the connecting maps of `Ext(X, -)` along an exact functor. -/
private lemma mapExactFunctor_comp_extClass (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {X : C} {Y : D} (i : Y ⟶ F.obj X) {S : ShortComplex C}
    {T : ShortComplex D} (hS : S.ShortExact) (hT : T.ShortExact) (ψ : S.map F ⟶ T) {n : ℕ}
    (e : Ext X S.X₃ n) :
    (Ext.mk₀ i).comp (((e.comp hS.extClass rfl).mapExactFunctor F).comp (Ext.mk₀ ψ.τ₁)
        (add_zero (n + 1))) (zero_add (n + 1)) =
      ((Ext.mk₀ i).comp ((e.mapExactFunctor F).comp (Ext.mk₀ ψ.τ₃) (add_zero n))
        (zero_add n)).comp hT.extClass rfl := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    comp_extClass_comp_mk₀ (hS.map_of_exact F) hT ψ (e.mapExactFunctor F),
    Ext.comp_assoc _ _ _ (zero_add n) rfl (by lia)]

end Abstract

section Functoriality

variable {G} {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {A B C A' B' C' : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] [AddCommGroup B] [TopologicalSpace B]
  [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B] [AddCommGroup C]
  [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C] [ContinuousSMul G C]
  [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A'] [AddCommGroup B']
  [TopologicalSpace B'] [DiscreteTopology B'] [AddCommGroup C'] [TopologicalSpace C']
  [DiscreteTopology C']

/-- The connecting map `Extⁿ(ℤ, C) → Extⁿ⁺¹(ℤ, A)` of a short exact sequence. -/
private noncomputable def extDelta (S : DiscreteShortExact G A B C) (n : ℕ) :
    Ext (trivialZ G) (of G C) n →+ Ext (trivialZ G) (of G A) (n + 1) :=
  (shortExact_shortComplexOf S).extClass.postcomp (trivialZ G) rfl

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
private lemma extDelta_apply (S : DiscreteShortExact G A B C) {n : ℕ}
    (e : Ext (trivialZ G) (of G C) n) :
    extDelta S n e = e.comp (shortExact_shortComplexOf S).extClass rfl := rfl

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
private lemma extDelta_surjective (S : DiscreteShortExact G A B C) [hB : Injective (of G B)]
    (n : ℕ) : Function.Surjective (extDelta S n) := fun x ↦
  have : Injective (shortComplexOf S).X₂ := hB
  Ext.covariant_sequence_exact₁ _ (shortExact_shortComplexOf S) x (Ext.eq_zero_of_injective _) rfl

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
private lemma extDelta_eq_zero_iff (S : DiscreteShortExact G A B C) {n : ℕ}
    (e : Ext (trivialZ G) (of G C) n) :
    extDelta S n e = 0 ↔ ∃ x : Ext (trivialZ G) (of G B) n,
      x.comp (Ext.mk₀ (ofHom { S.proj with map_smul' := S.proj_equivariant })) (add_zero n) =
        e := by
  refine ⟨Ext.covariant_sequence_exact₃ _ (shortExact_shortComplexOf S) e rfl, ?_⟩
  rintro ⟨x, rfl⟩
  exact (Ext.comp_assoc_of_second_deg_zero x (Ext.mk₀ (shortComplexOf S).g)
    (shortExact_shortComplexOf S).extClass rfl).trans
      ((congrArg (fun y ↦ x.comp y rfl) (shortExact_shortComplexOf S).comp_extClass).trans
        (Ext.comp_zero _ _ _ _ _))

/-- The connecting map `Hⁿ(G, C) → Hⁿ⁺¹(G, A)` of a short exact sequence, as an additive map. -/
private noncomputable def cohDelta (S : DiscreteShortExact G A B C) (n : ℕ) :
    continuousCohomology.{0, u, u} n (ofDiscreteModule ℤ G C) →+
      continuousCohomology.{0, u, u} (n + 1) (ofDiscreteModule ℤ G A) :=
  (S.delta n).hom.toLinearMap.toAddMonoidHom

omit [TotallyDisconnectedSpace G] [ContinuousSMul G A] [ContinuousSMul G C] in
private lemma cohDelta_surjective (S : DiscreteShortExact G A B C) (n : ℕ)
    [Subsingleton (continuousCohomology.{0, u, u} (n + 1) (ofDiscreteModule ℤ G B))] :
    Function.Surjective (cohDelta S n) :=
  fun y ↦ (S.longExact_exact₁ n y).1 (Subsingleton.elim _ _)

omit [TotallyDisconnectedSpace G] [ContinuousSMul G A] [ContinuousSMul G C] in
private lemma cohDelta_eq_zero_iff (S : DiscreteShortExact G A B C) {n : ℕ}
    (x : continuousCohomology.{0, u, u} n (ofDiscreteModule ℤ G C)) :
    cohDelta S n x = 0 ↔ ∃ y : continuousCohomology.{0, u, u} n (ofDiscreteModule ℤ G B),
      (coeffMap.{0, u, u} (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant)
        n).hom y = x :=
  S.longExact_exact₃ n x

omit [TotallyDisconnectedSpace G] [ContinuousSMul G A] [ContinuousSMul G C] in
private lemma cohDelta_map [CompactSpace H] [DistribMulAction H A'] [ContinuousSMul H A']
    [DistribMulAction H B'] [ContinuousSMul H B'] [DistribMulAction H C'] [ContinuousSMul H C']
    (S : DiscreteShortExact G A B C) (T : DiscreteShortExact H A' B' C') (φ : H →ₜ* G)
    (fA : A →+ A') (fB : B →+ B') (fC : C →+ C')
    (hA : ∀ (h : H) (a : A), fA (φ h • a) = h • fA a)
    (hB : ∀ (h : H) (b : B), fB (φ h • b) = h • fB b)
    (hC : ∀ (h : H) (c : C), fC (φ h • c) = h • fC c)
    (hincl : ∀ a, fB (S.incl a) = T.incl (fA a)) (hproj : ∀ b, fC (S.proj b) = T.proj (fB b))
    {n : ℕ} (x : continuousCohomology.{0, u, u} n (ofDiscreteModule ℤ G C)) :
    (_root_.ContinuousCohomology.map.{0, u, u} φ
        (ofDiscreteModulePair (φ : H →* G) fA.toIntLinearMap hA) (n + 1)).hom (cohDelta S n x) =
      cohDelta T n ((_root_.ContinuousCohomology.map.{0, u, u} φ
        (ofDiscreteModulePair (φ : H →* G) fC.toIntLinearMap hC) n).hom x) := by
  have h := ConcreteCategory.congr_hom (S.delta_map T φ fA fB fC hA hB hC hincl hproj n) x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact h

omit [TotallyDisconnectedSpace G] [ContinuousSMul G A] [ContinuousSMul G C] in
private lemma cohDelta_coeffMap [DistribMulAction G A'] [ContinuousSMul G A']
    [DistribMulAction G B'] [ContinuousSMul G B'] [DistribMulAction G C'] [ContinuousSMul G C']
    (S : DiscreteShortExact G A B C) (T : DiscreteShortExact G A' B' C') (fA : A →+[G] A')
    (fB : B →+[G] B') (fC : C →+[G] C') (hincl : ∀ a, fB (S.incl a) = T.incl (fA a))
    (hproj : ∀ b, fC (S.proj b) = T.proj (fB b)) {n : ℕ}
    (x : continuousCohomology.{0, u, u} n (ofDiscreteModule ℤ G C)) :
    (coeffMap.{0, u, u} (ofDiscreteModuleMap fA.toAddMonoidHom.toIntLinearMap
        fun g m ↦ map_smul fA g m) (n + 1)).hom (cohDelta S n x) =
      cohDelta T n ((coeffMap.{0, u, u} (ofDiscreteModuleMap fC.toAddMonoidHom.toIntLinearMap
        fun g m ↦ map_smul fC g m) n).hom x) := by
  have h := ConcreteCategory.congr_hom (S.delta_naturality T fA fB fC hincl hproj n) x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  exact h

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The connecting maps of `Ext(ℤ, -)` are natural in the short exact sequence. -/
private lemma ext_delta_naturality [DistribMulAction G A'] [ContinuousSMul G A']
    [DistribMulAction G B'] [ContinuousSMul G B'] [DistribMulAction G C'] [ContinuousSMul G C']
    (S : DiscreteShortExact G A B C) (T : DiscreteShortExact G A' B' C') (fA : A →+[G] A')
    (fB : B →+[G] B') (fC : C →+[G] C') (hincl : ∀ a, fB (S.incl a) = T.incl (fA a))
    (hproj : ∀ b, fC (S.proj b) = T.proj (fB b)) {n : ℕ}
    (e : Ext (trivialZ G) (of G C) n) :
    (extDelta S n e).comp (Ext.mk₀ (ofHom fA)) (add_zero (n + 1)) =
      extDelta T n (e.comp (Ext.mk₀ (ofHom fC)) (add_zero n)) := by
  let ψ : shortComplexOf S ⟶ shortComplexOf T :=
    ShortComplex.homMk (ofHom fA) (ofHom fB) (ofHom fC)
      ((smooth G).ι.map_injective (by ext a; exact (hincl a).symm))
      ((smooth G).ι.map_injective (by ext b; exact (hproj b).symm))
  exact comp_extClass_comp_mk₀ (shortExact_shortComplexOf S) (shortExact_shortComplexOf T) ψ e

/-- The map `Extⁿ_G(ℤ, A) → Extⁿ_H(ℤ, A')` induced by a compatible pair. -/
private noncomputable def extPair [DistribMulAction H A'] [ContinuousSMul H A'] (φ : H →ₜ* G)
    (f : A →+ A') (hf : ∀ (h : H) (a : A), f (φ h • a) = h • f a) {n : ℕ}
    (e : Ext (trivialZ G) (of G A) n) : Ext (trivialZ H) (of H A') n :=
  (Ext.mk₀ (resTrivialZIso φ).inv).comp
    ((e.mapExactFunctor (res φ)).comp (Ext.mk₀ (resOfHom φ f hf)) (add_zero n)) (zero_add n)

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The maps of `Ext(ℤ, -)` induced by compatible pairs commute with the connecting maps. -/
private lemma extPair_delta [DistribMulAction H A'] [ContinuousSMul H A']
    [DistribMulAction H B'] [ContinuousSMul H B'] [DistribMulAction H C'] [ContinuousSMul H C']
    (S : DiscreteShortExact G A B C) (T : DiscreteShortExact H A' B' C') (φ : H →ₜ* G)
    (fA : A →+ A') (fB : B →+ B') (fC : C →+ C')
    (hA : ∀ (h : H) (a : A), fA (φ h • a) = h • fA a)
    (hB : ∀ (h : H) (b : B), fB (φ h • b) = h • fB b)
    (hC : ∀ (h : H) (c : C), fC (φ h • c) = h • fC c)
    (hincl : ∀ a, fB (S.incl a) = T.incl (fA a)) (hproj : ∀ b, fC (S.proj b) = T.proj (fB b))
    {n : ℕ} (e : Ext (trivialZ G) (of G C) n) :
    extPair φ fA hA (extDelta S n e) = extDelta T n (extPair φ fC hC e) := by
  let ψ : (shortComplexOf S).map (res φ) ⟶ shortComplexOf T :=
    ShortComplex.homMk (resOfHom φ fA hA) (resOfHom φ fB hB) (resOfHom φ fC hC)
      ((smooth H).ι.map_injective (by ext a; exact (hincl a).symm))
      ((smooth H).ι.map_injective (by ext b; exact (hproj b).symm))
  exact mapExactFunctor_comp_extClass (res φ) (resTrivialZIso φ).inv
    (shortExact_shortComplexOf S) (shortExact_shortComplexOf T) ψ e

end Functoriality

/-- A short exact sequence `0 → M → I → Q → 0` of discrete `G`-modules whose middle term effaces
both `Ext(ℤ, -)` and continuous cohomology in positive degrees. -/
private structure Effacement (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] where
  /-- The middle term. -/
  I : Type u
  /-- The quotient. -/
  Q : Type u
  [addCommGroupI : AddCommGroup I]
  [topologicalSpaceI : TopologicalSpace I]
  [discreteTopologyI : DiscreteTopology I]
  [distribMulActionI : DistribMulAction G I]
  [continuousSMulI : ContinuousSMul G I]
  [addCommGroupQ : AddCommGroup Q]
  [topologicalSpaceQ : TopologicalSpace Q]
  [discreteTopologyQ : DiscreteTopology Q]
  [distribMulActionQ : DistribMulAction G Q]
  [continuousSMulQ : ContinuousSMul G Q]
  /-- The short exact sequence. -/
  S : DiscreteShortExact G M I Q
  injective : Injective (of G I)
  acyclic (n : ℕ) : Subsingleton (continuousCohomology.{0, u, u} (n + 1) (ofDiscreteModule ℤ G I))
  /-- A compatible pair out of the kernel of a short exact sequence extends to a morphism from that
  sequence to `S`. -/
  extend {G' : Type u} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {A B C : Type u}
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G' A]
    [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G' B]
    [ContinuousSMul G' B] [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G' C] (T : DiscreteShortExact G' A B C) (φ : G →ₜ* G') (f : A →+ M)
    (hf : ∀ (g : G) (a : A), f (φ g • a) = g • f a) :
    ∃ (fB : B →+ I) (fC : C →+ Q), (∀ (g : G) (b : B), fB (φ g • b) = g • fB b) ∧
      (∀ (g : G) (c : C), fC (φ g • c) = g • fC c) ∧
      (∀ a : A, fB (T.incl a) = S.incl (f a)) ∧ ∀ b : B, fC (T.proj b) = S.proj (fB b)

attribute [instance] Effacement.addCommGroupI Effacement.topologicalSpaceI
  Effacement.discreteTopologyI Effacement.distribMulActionI Effacement.continuousSMulI
  Effacement.addCommGroupQ Effacement.topologicalSpaceQ Effacement.discreteTopologyQ
  Effacement.distribMulActionQ Effacement.continuousSMulQ Effacement.injective Effacement.acyclic

omit [TotallyDisconnectedSpace G] in
/-- Every discrete module embeds into an injective, cohomologically trivial one. -/
private lemma nonempty_effacement (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] :
    Nonempty (Effacement G M) :=
  ⟨{ I := InjCoind G M
     Q := InjCoindQuotient G M
     S := injCoindShortExact G M
     injective := inferInstance
     acyclic := fun n ↦ subsingleton_continuousCohomology_discreteCoind_bot_int G (InjHull M) n
     extend := fun T φ f hf ↦ exists_extend_injCoindShortExact T φ f hf }⟩

/-- A comparison of `Extⁿ(ℤ, -)` with continuous cohomology in the single degree `n`, natural in
the coefficients. -/
private structure Stage (n : ℕ) where
  /-- The identification `Extⁿ(ℤ, M) ≃+ Hⁿ(G, M)`. -/
  iso (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] :
    Ext (trivialZ G) (of G M) n ≃+ continuousCohomology.{0, u, u} n (ofDiscreteModule ℤ G M)
  /-- Naturality in the coefficients. -/
  iso_comp_mk₀ (M N : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [AddCommGroup N] [TopologicalSpace N]
    [DiscreteTopology N] [DistribMulAction G N] [ContinuousSMul G N] (f : M →+[G] N)
    (e : Ext (trivialZ G) (of G M) n) :
    iso N (e.comp (Ext.mk₀ (ofHom f)) (add_zero n)) =
      (coeffMap.{0, u, u} (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap
        fun g m ↦ map_smul f g m) n).hom (iso M e)

variable {G}

/-- Two surjections with the same kernel have isomorphic targets. -/
private lemma exists_addEquiv_of_ker_eq {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] (p : X →+ Y) (q : X →+ Z) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : ∀ x, p x = 0 ↔ q x = 0) :
    ∃ e : Y ≃+ Z, ∀ x, e (p x) = q x := by
  have hker : p.ker = q.ker := by ext x; exact h x
  refine ⟨((QuotientAddGroup.quotientKerEquivOfSurjective p hp).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective q hq), fun x ↦ ?_⟩
  have hx : (QuotientAddGroup.quotientKerEquivOfSurjective p hp).symm (p x) =
      (x : X ⧸ p.ker) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, hx]
  rfl

section Zero

variable (M N : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [AddCommGroup N] [TopologicalSpace N]
  [DiscreteTopology N] [DistribMulAction G N] [ContinuousSMul G N]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- In degree zero both theories are the invariants of `M`. -/
private lemma exists_iso_zero :
    ∃ e : Ext (trivialZ G) (of G M) 0 ≃+ continuousCohomology.{0, u, u} 0 (ofDiscreteModule ℤ G M),
      ∀ f : trivialZ G ⟶ of G M,
        e (Ext.mk₀ f) = degreeZeroClass (ofDiscreteModule ℤ G M) (evalOne f)
          (evalOne_invariant f) := by
  have hadd (x y : continuousCohomology.{0, u, u} 0 (ofDiscreteModule ℤ G M))
      (h : (((_root_.ContinuousCohomology.zeroIso _).hom x).1 : M) =
        ((_root_.ContinuousCohomology.zeroIso _).hom y).1) : x = y :=
    (ConcreteCategory.bijective_of_isIso
      (_root_.ContinuousCohomology.zeroIso (ofDiscreteModule ℤ G M)).hom).1 (Subtype.ext h)
  let F : (trivialZ G ⟶ of G M) →+ continuousCohomology.{0, u, u} 0 (ofDiscreteModule ℤ G M) :=
    AddMonoidHom.mk' (fun f ↦ degreeZeroClass (ofDiscreteModule ℤ G M) (evalOne f)
      (evalOne_invariant f)) fun f g ↦ hadd _ _ (by
        rw [_root_.map_add]
        refine (coe_zeroIso_hom_degreeZeroClass (X := ofDiscreteModule ℤ G M) _ _).trans ?_
        exact (congrArg₂ (· + ·)
          (coe_zeroIso_hom_degreeZeroClass (X := ofDiscreteModule ℤ G M) (evalOne f)
            (evalOne_invariant f))
          (coe_zeroIso_hom_degreeZeroClass (X := ofDiscreteModule ℤ G M) (evalOne g)
            (evalOne_invariant g))).symm)
  have hF : Function.Bijective F := by
    constructor
    · intro f g hfg
      have h1 : evalOne f = evalOne g :=
        (coe_zeroIso_hom_degreeZeroClass (X := ofDiscreteModule ℤ G M) (evalOne f)
          (evalOne_invariant f)).symm.trans ((congrArg (fun x ↦
            (((_root_.ContinuousCohomology.zeroIso (ofDiscreteModule ℤ G M)).hom x).1 : M))
              hfg).trans
          (coe_zeroIso_hom_degreeZeroClass (X := ofDiscreteModule ℤ G M) (evalOne g)
            (evalOne_invariant g)))
      refine (smooth G).ι.map_injective (Rep.hom_ext ?_)
      refine DFunLike.ext _ _ fun n ↦ ?_
      have hn : n = n.down • (ULift.up 1 : ULift.{u} ℤ) :=
        ULift.ext _ _ (by simp)
      rw [hn]
      exact (map_zsmul f.hom.hom _ _).trans
        ((congrArg (n.down • ·) h1).trans (map_zsmul g.hom.hom _ _).symm)
    · intro x
      obtain ⟨u, hu, rfl⟩ := exists_degreeZeroClass_eq x
      let u' : M := u
      have hu' (g : G) : g • u' = u' := hu g
      obtain ⟨f, hf⟩ := exists_hom_eq (A := (trivialZ G).obj) (B := (of G M).obj)
        ((zmultiplesHom M u').comp AddEquiv.ulift.toAddMonoidHom) (fun g n ↦ by
          change n.down • u' = g • (n.down • u')
          rw [smul_comm, hu'])
      refine ⟨ObjectProperty.homMk f, ?_⟩
      have h1 : evalOne (ObjectProperty.homMk f : trivialZ G ⟶ of G M) = u' :=
        (hf (ULift.up 1)).trans (one_zsmul u')
      refine hadd _ _ ((coe_zeroIso_hom_degreeZeroClass (X := ofDiscreteModule ℤ G M) _
        (evalOne_invariant (ObjectProperty.homMk f : trivialZ G ⟶ of G M))).trans (h1.trans ?_))
      exact (coe_zeroIso_hom_degreeZeroClass (X := ofDiscreteModule ℤ G M) u hu).symm
  exact ⟨Ext.addEquiv₀.trans (AddEquiv.ofBijective F hF), fun f ↦ by
    rw [AddEquiv.trans_apply]
    exact congrArg F (Ext.addEquiv₀.apply_symm_apply f)⟩

end Zero

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- The comparison in degree zero. -/
private lemma exists_stage_zero : ∃ s : Stage G 0,
    ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction G M] [ContinuousSMul G M] (f : trivialZ G ⟶ of G M),
      s.iso M (Ext.mk₀ f) = degreeZeroClass (ofDiscreteModule ℤ G M) (evalOne f)
        (evalOne_invariant f) := by
  choose iso hiso using fun (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] ↦ exists_iso_zero (G := G) M
  refine ⟨⟨iso, fun M N _ _ _ _ _ _ _ _ _ _ f e ↦ ?_⟩, hiso⟩
  obtain ⟨e, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
  rw [Ext.mk₀_comp_mk₀, hiso, hiso, coeffMap_def]
  let ψ : ofDiscreteModule ℤ G M ⟶ ofDiscreteModule ℤ G N :=
    ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap fun g m ↦ map_smul f g m
  exact (map_degreeZeroClass (X := ofDiscreteModule ℤ G M) (ContinuousMonoidHom.id G) ψ
    (evalOne e) (evalOne_invariant e)).symm

omit [TotallyDisconnectedSpace G] in
/-- The dimension shift for a single module `M`, through an effacement `0 → M → I → Q → 0`. -/
private lemma exists_iso_succ {n : ℕ} (s : Stage G n) (M : Type u) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] :
    ∃ (E : Effacement G M) (t : Ext (trivialZ G) (of G M) (n + 1) ≃+
        continuousCohomology.{0, u, u} (n + 1) (ofDiscreteModule ℤ G M)),
      ∀ e : Ext (trivialZ G) (of G E.Q) n,
        t (extDelta E.S n e) = cohDelta E.S n (s.iso E.Q e) := by
  obtain ⟨E⟩ := nonempty_effacement G M
  have hproj (x : Ext (trivialZ G) (of G E.I) n) :=
    s.iso_comp_mk₀ E.I E.Q { E.S.proj with map_smul' := E.S.proj_equivariant } x
  have key (e : Ext (trivialZ G) (of G E.Q) n) :
      extDelta E.S n e = 0 ↔ cohDelta E.S n (s.iso E.Q e) = 0 := by
    rw [extDelta_eq_zero_iff, cohDelta_eq_zero_iff]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨s.iso E.I x, (hproj x).symm⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := (s.iso E.I).surjective y
      exact ⟨x, (s.iso E.Q).injective ((hproj x).trans hy)⟩
  obtain ⟨t, ht⟩ := exists_addEquiv_of_ker_eq (extDelta E.S n)
    ((cohDelta E.S n).comp (s.iso E.Q).toAddMonoidHom) (extDelta_surjective E.S n) (by
      rw [AddMonoidHom.coe_comp]
      exact (cohDelta_surjective E.S n).comp (s.iso E.Q).surjective) fun e ↦ by
      rw [AddMonoidHom.comp_apply]
      exact key e
  exact ⟨E, t, ht⟩

omit [TotallyDisconnectedSpace G] in
/-- **The dimension shift.** A comparison in degree `n` induces one in degree `n + 1`, compatible
with the connecting maps of all short exact sequences. -/
private lemma exists_stage_succ {n : ℕ} (s : Stage G n) : ∃ t : Stage G (n + 1),
    ∀ (A B C : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction G A] [ContinuousSMul G A] [AddCommGroup B] [TopologicalSpace B]
      [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B] [AddCommGroup C]
      [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C] [ContinuousSMul G C]
      (S : DiscreteShortExact G A B C) (e : Ext (trivialZ G) (of G C) n),
      t.iso A (extDelta S n e) =
        cohDelta S n (s.iso C e) := by
  choose E iso hiso using exists_iso_succ s
  -- compatibility with an arbitrary map out of the kernel of an arbitrary short exact sequence
  have main (A B C N : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction G A] [ContinuousSMul G A] [AddCommGroup B] [TopologicalSpace B]
      [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B] [AddCommGroup C]
      [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C] [ContinuousSMul G C]
      [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
      [ContinuousSMul G N] (S : DiscreteShortExact G A B C) (f : A →+[G] N)
      (e : Ext (trivialZ G) (of G C) n) :
      iso N ((extDelta S n e).comp (Ext.mk₀ (ofHom f))
        (add_zero (n + 1))) =
        (coeffMap.{0, u, u} (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap
          fun g m ↦ map_smul f g m) (n + 1)).hom (cohDelta S n (s.iso C e)) := by
    obtain ⟨fB, fC, hB, hC, hincl, hproj⟩ := (E N).extend S
      (ContinuousMonoidHom.id G) f.toAddMonoidHom (fun g a ↦ map_smul f g a)
    let gB : B →+[G] (E N).I := { fB with map_smul' := hB }
    let gC : C →+[G] (E N).Q := { fC with map_smul' := hC }
    rw [ext_delta_naturality S (E N).S f gB gC hincl hproj, hiso,
      s.iso_comp_mk₀]
    exact (cohDelta_coeffMap S (E N).S f gB gC hincl hproj (s.iso C e)).symm
  have hdelta (A B C : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction G A] [ContinuousSMul G A] [AddCommGroup B] [TopologicalSpace B]
      [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B] [AddCommGroup C]
      [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C] [ContinuousSMul G C]
      (S : DiscreteShortExact G A B C) (e : Ext (trivialZ G) (of G C) n) :
      iso A (extDelta S n e) = cohDelta S n (s.iso C e) := by
    have h := main A B C A S (DistribMulActionHom.id G) e
    let i : A →+[G] A := DistribMulActionHom.id G
    have h1 : ofHom i = 𝟙 _ := rfl
    have h2 : ofDiscreteModuleMap i.toAddMonoidHom.toIntLinearMap (fun g m ↦ map_smul i g m) =
          𝟙 (ofDiscreteModule ℤ G A) := rfl
    rw [h1, Ext.comp_mk₀_id, h2] at h
    simpa using h
  refine ⟨⟨iso, fun M N _ _ _ _ _ _ _ _ _ _ f e ↦ ?_⟩, hdelta⟩
  obtain ⟨e, rfl⟩ := extDelta_surjective (E M).S n e
  exact (main _ _ _ _ (E M).S f e).trans (congrArg _ (hiso M e).symm)

end ExtComparison

-- the linter would ask to drop `[TotallyDisconnectedSpace G]`, which is part of the statement
set_option linter.unusedSectionVars false in
/-- **Standard result.** For a profinite group `G`, the groups `Extⁿ(ℤ, M)` of the category of
discrete `G`-modules are the continuous cochain cohomology groups `Hⁿ(G, M)`, compatibly with
degree zero, with coefficient maps and with connecting maps: there is an `ExtComparison G`. Both
sides are `δ`-functors on discrete `G`-modules with the degree-zero term `M ↦ M^G`, and both are
universal: `Ext(ℤ, -)` as a derived functor, and continuous cohomology because it vanishes in
positive degrees on the coinduced modules `C(G, A)`, into which every discrete module embeds.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, §0, p. 4
("In particular, `Ext^r_G(ℤ, N) = H^r(G, N)`"), where `H^r(G, -)` is defined with continuous
cochains (p. 2); J.-P. Serre, *Galois Cohomology*, Springer, 1997, Chapter I, §2.2; for the
uniqueness of morphisms out of a universal `δ`-functor, C. A. Weibel, *An Introduction to
Homological Algebra*, Cambridge University Press, 1994, Theorem 2.4.7 and Definition 2.1.4.

The proof constructs the comparison by induction on the degree, along the short exact sequences
`0 → M → C(G, D) → C(G, D) ⧸ M → 0` with `D` an injective abelian group containing `M`
(`injCoindShortExact`): the middle term is injective, so it has no higher `Ext`, and it is
coinduced, so it has no higher continuous cohomology. In both theories degree `n + 1` of `M` is therefore the
quotient of degree `n` of `C(G, D) ⧸ M` by the image of degree `n` of `C(G, D)`. -/
theorem nonempty_extComparison : Nonempty (ExtComparison G) := by
  obtain ⟨s₀, h₀⟩ := ExtComparison.exists_stage_zero (G := G)
  choose next hnext using fun n ↦ ExtComparison.exists_stage_succ (G := G) (n := n)
  let s : ∀ n, ExtComparison.Stage G n := fun n ↦ Nat.rec s₀ next n
  exact ⟨{
    iso := fun n ↦ (s n).iso
    iso_mk₀ := h₀
    iso_comp_mk₀ := fun M N _ _ _ _ _ _ _ _ _ _ f n e ↦ (s n).iso_comp_mk₀ M N f e
    iso_comp_extClass := fun A B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S n e ↦
      hnext n (s n) A B C S e }⟩

-- the linter would ask to drop `[TotallyDisconnectedSpace G]`, which is part of the statement
set_option linter.unusedSectionVars false in
open DiscreteMod ExtComparison in
/-- **Standard result.** The comparisons of `Ext` with continuous cohomology (`ExtComparison`)
commute with restriction along a continuous homomorphism `φ : H → G` of profinite groups. Let
`f : M → N` be a compatible pair, an additive map from a discrete `G`-module to a discrete
`H`-module with `f (φ h • m) = h • f m`. Then the map `Extⁿ_G(ℤ, M) → Extⁿ_H(ℤ, N)` induced by the
exact functor `res φ` and by `f` corresponds to the map `Hⁿ(G, M) → Hⁿ(H, N)` of continuous
cohomology induced by the pair (`ContinuousCohomology.map`). For `M = N` this is the restriction
map, and for `φ` the identity a coefficient map.

Both composites `Extⁿ_G(ℤ, M) → Hⁿ(H, res M)` are morphisms of `δ`-functors out of the universal
`δ`-functor `Ext_G(ℤ, -)` (the restriction of continuous cohomology commutes with connecting maps,
`TauCeti.ContCohomology.DiscreteShortExact.delta_map`), and they agree in degree zero. So they
agree, and the general pair follows by naturality. C. A. Weibel, *An Introduction to Homological
Algebra*, Cambridge University Press, 1994, Theorem 2.4.7 and Definition 2.1.4; J. S. Milne,
*Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, §0, p. 4. The proof is an
induction on the degree, along the same short exact sequences as for `nonempty_extComparison`. -/
theorem ExtComparison.iso_res {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (cG : ExtComparison G) (cH : ExtComparison H)
    (φ : H →ₜ* G) {M N : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [AddCommGroup N] [TopologicalSpace N]
    [DiscreteTopology N] [DistribMulAction H N] [ContinuousSMul H N] (f : M →+ N)
    (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (n : ℕ)
    (e : Ext (trivialZ G) (of G M) n) :
    cH.iso n N ((Ext.mk₀ (resTrivialZIso φ).inv).comp
        ((e.mapExactFunctor (res φ)).comp (Ext.mk₀ (resOfHom φ f hf)) (add_zero n))
        (zero_add n)) =
      (_root_.ContinuousCohomology.map φ
        (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap hf) n).hom (cG.iso n M e) := by
  change cH.iso n N (extPair φ f hf e) = _
  induction n generalizing M N with
  | zero =>
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 e
    rw [extPair, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, cH.iso_mk₀,
      cG.iso_mk₀]
    exact (map_degreeZeroClass φ (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap hf)
      (evalOne g) (evalOne_invariant g)).symm
  | succ n ih =>
    obtain ⟨E⟩ := nonempty_effacement G M
    obtain ⟨E'⟩ := nonempty_effacement H N
    obtain ⟨e, rfl⟩ := extDelta_surjective E.S n e
    obtain ⟨fB, fC, hB, hC, hincl, hproj⟩ := E'.extend E.S φ f hf
    rw [extPair_delta E.S E'.S φ f fB fC hf hB hC hincl hproj e, extDelta_apply, extDelta_apply,
      cH.iso_comp_extClass, cG.iso_comp_extClass]
    refine (congrArg (E'.S.delta n).hom (ih fC hC e)).trans ?_
    exact (cohDelta_map E.S E'.S φ f fB fC hf hB hC hincl hproj (cG.iso n E.Q e)).symm

end Comparison

end SectionConjecture.Standard
