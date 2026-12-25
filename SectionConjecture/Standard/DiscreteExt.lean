import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic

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
`Extⁿ(ℤ, M) ≅ Hⁿ(G, M)`, for a profinite `G`. It is stated as the standard result
`nonempty_extComparison` (with `ExtComparison` recording what the comparison respects), together
with its compatibility with restriction (`ExtComparison.iso_res`) and the comparison
`Extⁿ_G(M, N) ≅ Extⁿ_G(ℤ, Hom(M, N))` for finite `M` and `#M`-divisible `N`
(`nonempty_ext_addEquiv_ext_internalHom`).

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
Searched Mathlib, TauCeti, openai/math and ClassFieldTheory: none has `Ext` groups of discrete
modules over a profinite group. TauCeti identifies the discrete `G`-modules with the smooth
discrete objects of `TopRep ℤ G` (`TauCeti.discreteRepEquivSmoothTopRep`) and has the long exact
sequence of continuous cohomology (`TauCeti.ContCohomology.DiscreteShortExact.delta`), but gives
no abelian structure and no `Ext`. -/
theorem nonempty_extComparison : Nonempty (ExtComparison G) := by
  sorry

open DiscreteMod in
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
*Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, §0, p. 4. Searched as for
`nonempty_extComparison`. -/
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
  sorry

/-- **Standard result.** Let `G` be a profinite group, `M` a finite discrete `G`-module and `N` a
discrete `G`-module divisible by `#M`. Then `Extⁿ_G(M, N) ≅ Extⁿ_G(ℤ, Hom(M, N))` for every `n`,
where `Hom(M, N) = InternalHom G M N` is the group of homomorphisms with the action
`(g φ)(m) = g φ(g⁻¹ m)`. It is the spectral sequence `H^r(G, Ext^s_ℤ(M, N)) ⇒ Ext^{r+s}_G(M, N)`,
whose terms with `s ≥ 1` vanish: `Ext¹_ℤ(M, N) = 0` since `N` is divisible by the orders of the
elements of `M`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Example 0.8,
p. 7 (Theorem 0.3 with `H = {1}`). Searched as for `nonempty_extComparison`; TauCeti's
`InternalHom` is the discrete module `Hom(M, N)`, with no relation to `Ext`. -/
theorem nonempty_ext_addEquiv_ext_internalHom (M N : Type u) [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]
    [Finite M] [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N] (hN : ∀ y : N, ∃ x : N, Nat.card M • x = y)
    (n : ℕ) :
    Nonempty (Ext (DiscreteMod.of G M) (DiscreteMod.of G N) n ≃+
      Ext (DiscreteMod.trivialZ G) (DiscreteMod.of G (InternalHom G M N)) n) := by
  sorry

end Comparison

end SectionConjecture.Standard
