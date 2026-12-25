import SectionConjecture.Standard.DiscreteExt
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.GroupTheory.Index

/-!
# Class formations and the Tate–Nakayama theorem, in `Ext` form

Let `G` be a profinite group and `C` a discrete `G`-module. For each open subgroup `U` write
`Hⁿ(U, C) = Extⁿ_U(ℤ, C)` (`DiscreteMod.cohSub`), with `Ext` in the category of discrete
`U`-modules (`Standard/DiscreteExt.lean`). A **`p`-class formation** is a family of injective
invariant maps `inv U : H²(U, C) → ℚ/ℤ` satisfying the axioms of J. S. Milne, *Arithmetic Duality
Theorems*, 2nd ed., Chapter I, §1 (1.1) and p. 25, with `P = {p}` (`DiscreteMod.IsPClassFormation`).
For a discrete `G`-module `M` and `r ≤ 2`, Milne's map
`α^r(G, M) : Ext^r_G(M, C) → Hom(H^{2-r}(G, M), ℚ/ℤ)` sends `x` to `y ↦ inv(y ∘ x)`, with the
Yoneda product `∘` (`DiscreteMod.alphaMap`).

The Tate–Nakayama theorem in this form (Milne, Theorems 1.8 and 1.13) is stated in two parts, for
a finite discrete `G`-module `M` such that `(G, C, inv)` is a `p`-class formation for every prime
`p` dividing the order of `M`:
* `bijective_alphaMap_two_and_subsingleton_ext`: `α²(G, M)` is bijective and `Ext^r_G(M, C) = 0`
  for `r ≥ 3` (Milne 1.13 (a));
* `bijective_alphaMap_one`: `α¹(G, M)` is bijective if `α¹(U, ℤ/p^m)` is bijective for all such
  `p`, all open subgroups `U` and all `m` (Milne 1.13 (b)).
Milne states 1.13 for one prime at a time, on `p`-primary components; a finite module is the
direct sum of its primary components.

These are piece A of the plan on issue #1768 for Poitou–Tate duality: there `G = G_{K,S}` and
`C = C_S` is the module of `S`-idèle classes (`Standard/SIdeles.lean`).
-/

namespace SectionConjecture.Standard

open CategoryTheory Abelian

universe u

namespace DiscreteMod

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H]

/-- Restriction `Extⁿ_G(ℤ, A) → Extⁿ_H(ℤ, A)` along a continuous homomorphism `φ : H → G`. -/
noncomputable def resExt (φ : H →ₜ* G) (A : DiscreteMod G) (n : ℕ) :
    Ext (trivialZ G) A n →+ Ext (trivialZ H) ((res φ).obj A) n :=
  AddMonoidHom.mk' (fun e ↦ (Ext.mk₀ (resTrivialZIso φ).inv).comp (e.mapExactFunctor (res φ))
    (zero_add n)) fun a b ↦ by rw [Ext.mapExactFunctor_add, Ext.comp_add]

variable (G) in
/-- The trivial discrete `G`-module `ℤ/n`. -/
abbrev trivialZMod (n : ℕ) : DiscreteMod G :=
  ⟨Rep.trivial ℤ G (ULift.{u} (ZMod n)), fun a ↦ by
    convert isOpen_univ
    ext g
    simp [mem_stab]⟩

/-- The inclusion of a subgroup, as a continuous homomorphism. -/
def subgroupIncl (U : Subgroup G) : U →ₜ* G :=
  ⟨U.subtype, continuous_subtype_val⟩

/-- The inclusion of a subgroup `V ≤ U`, as a continuous homomorphism. -/
def subgroupInclusion {U V : Subgroup G} (h : V ≤ U) : V →ₜ* U :=
  ⟨Subgroup.inclusion h, continuous_subtype_val.subtype_mk _⟩

/-- `Hⁿ(U, C) = Extⁿ_U(ℤ, C)` for a subgroup `U` of `G` and a discrete `G`-module `C`. -/
abbrev cohSub (U : Subgroup G) (C : DiscreteMod G) (n : ℕ) : Type (u + 1) :=
  Ext (trivialZ U) ((res (subgroupIncl U)).obj C) n

/-- Restriction `Hⁿ(U, C) → Hⁿ(V, C)` for subgroups `V ≤ U`. -/
noncomputable def resSub {U V : Subgroup G} (h : V ≤ U) (C : DiscreteMod G) (n : ℕ) :
    cohSub U C n →+ cohSub V C n :=
  resExt (subgroupInclusion h) ((res (subgroupIncl U)).obj C) n

/-- Milne's map `α^r(G, M) : Ext^r_G(M, C) → Hom(H^{2-r}(G, M), ℚ/ℤ)`, `x ↦ (y ↦ ι(y ∘ x))`, for
`r ≤ 2`, a map `ι : H²(G, C) → ℚ/ℤ` and the Yoneda product `∘`. -/
noncomputable def alphaMap {C : DiscreteMod G} (ι : Ext (trivialZ G) C 2 →+ AddCircle (1 : ℚ))
    (M : DiscreteMod G) (r : ℕ) (hr : r ≤ 2) :
    Ext M C r →+ (Ext (trivialZ G) M (2 - r) →+ AddCircle (1 : ℚ)) :=
  AddMonoidHom.mk' (fun x ↦ ι.comp (AddMonoidHom.mk' (fun y ↦ y.comp x (Nat.sub_add_cancel hr))
    fun a b ↦ Ext.add_comp a b x _)) fun x x' ↦ AddMonoidHom.ext fun y ↦ by
      simp [Ext.comp_add]

/-- **A `p`-class formation** (J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I,
§1: (1.1), p. 17, and the definition of a `P`-class formation, p. 25, with `P = {p}`): invariant
maps `inv U : H²(U, C) → ℚ/ℤ`, for the open subgroups `U` of `G`, such that
* `H¹(U, C) = 0` (1.1a);
* `inv U` is injective;
* `inv V ∘ Res = (U : V) • inv U` for open `V ≤ U` (1.1b);
* for `V` open and normal in `U`, `inv U` maps the kernel of `Res : H²(U, C) → H²(V, C)` onto
  `(U : V)⁻¹ℤ/ℤ`: this is Milne's condition (a), that `inv_{U/V} : H²(U/V, C^V) → (U : V)⁻¹ℤ/ℤ` is
  bijective, as the inflation `H²(U/V, C^V) → H²(U, C)` is injective with image the kernel of
  `Res` since `H¹(V, C) = 0`;
* `inv U` maps onto the `p`-primary part of `ℚ/ℤ` (Milne's condition (b)).
The maps `inv U` are indexed by all subgroups; only those at open subgroups matter. -/
structure IsPClassFormation (p : ℕ) (C : DiscreteMod G)
    (inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)) : Prop where
  subsingleton_one : ∀ U : Subgroup G, IsOpen (U : Set G) → Subsingleton (cohSub U C 1)
  inv_injective : ∀ U : Subgroup G, IsOpen (U : Set G) → Function.Injective (inv U)
  inv_resSub : ∀ (U V : Subgroup G), IsOpen (V : Set G) → ∀ (h : V ≤ U) (x : cohSub U C 2),
    inv V (resSub h C 2 x) = V.relIndex U • inv U x
  inv_ker_resSub : ∀ (U V : Subgroup G), IsOpen (V : Set G) → ∀ h : V ≤ U,
    (V.subgroupOf U).Normal → ∀ a : AddCircle (1 : ℚ),
      V.relIndex U • a = 0 → ∃ x : cohSub U C 2, resSub h C 2 x = 0 ∧ inv U x = a
  inv_surjective_pPrimary : ∀ U : Subgroup G, IsOpen (U : Set G) → ∀ a : AddCircle (1 : ℚ),
    (∃ k : ℕ, p ^ k • a = 0) → ∃ x : cohSub U C 2, inv U x = a

/-- The invariant map `H²(G, C) → ℚ/ℤ` of `G` itself, through restriction to the subgroup `⊤`. -/
noncomputable def invTop {C : DiscreteMod G}
    (inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ)) :
    Ext (trivialZ G) C 2 →+ AddCircle (1 : ℚ) :=
  (inv ⊤).comp (resExt (subgroupIncl ⊤) C 2)

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Standard result.** Tate–Nakayama for a class formation, in degrees `r ≥ 2`. Let `G` be a
profinite group, `C` a discrete `G`-module with maps `inv` and `M` a finite discrete `G`-module
such that `(G, C, inv)` is a `p`-class formation (`IsPClassFormation`) for every prime `p` dividing
the order of `M`. Then `α²(G, M) : Ext²_G(M, C) → Hom(H⁰(G, M), ℚ/ℤ)`, `x ↦ (y ↦ inv(y ∘ x))`, is
bijective, and `Ext^r_G(M, C) = 0` for `r ≥ 3`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Theorem 1.13 (a),
p. 25 (for `r ≥ 3` the target `H^{2-r}(G, M)^*` is zero), applied to the `p`-primary components of
`M`, one prime at a time; it comes from Theorem 1.8 and its proof, pp. 21–24, which uses the
Tate–Nakayama theorem for finite groups (Milne, Theorem 0.3; J.-P. Serre, *Local Fields*, IX §8).
Piece A of the plan on issue #1768. Searched Mathlib, TauCeti, openai/math and ClassFieldTheory.
TauCeti has Artin–Tate class formations on finite layers, `TauCeti.ClassFieldTheory.ClassFormation`
(`NumberTheory/ClassFieldTheory/Formation/ClassFormation.lean`), with Tate's theorem `tateIso`
(Tate cohomology of the finite layers, in every degree) and the Artin map; it has no `Ext`, no
maps `α^r` and no Tate–Nakayama theorem for a module `M`. None of the others has class formations;
ClassFieldTheory has the class-field axiom for idèle classes, without `Ext`. -/
theorem bijective_alphaMap_two_and_subsingleton_ext (C : DiscreteMod G)
    (inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ))
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
    (hC : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → IsPClassFormation p C inv) :
    Function.Bijective (alphaMap (invTop inv) (of G M) 2 le_rfl) ∧
      ∀ r, 3 ≤ r → Subsingleton (Ext (of G M) C r) := by
  sorry

/-- **Standard result.** Tate–Nakayama for a class formation, in degree one. Let `G` be a
profinite group, `C` a discrete `G`-module with maps `inv` and `M` a finite discrete `G`-module
such that, for every prime `p` dividing the order of `M`, `(G, C, inv)` is a `p`-class formation
(`IsPClassFormation`) and `α¹(U, ℤ/p^m) : Ext¹_U(ℤ/p^m, C) → Hom(H¹(U, ℤ/p^m), ℚ/ℤ)` is bijective
for every open subgroup `U` and every `m`. Then
`α¹(G, M) : Ext¹_G(M, C) → Hom(H¹(G, M), ℚ/ℤ)`, `x ↦ (y ↦ inv(y ∘ x))`, is bijective.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter I, Theorem 1.13 (b),
p. 25, applied to the `p`-primary components of `M`, from the proof of Theorem 1.8, pp. 21–24.
Piece A of the plan on issue #1768. Searched as for
`bijective_alphaMap_two_and_subsingleton_ext`. -/
theorem bijective_alphaMap_one (C : DiscreteMod G)
    (inv : ∀ U : Subgroup G, cohSub U C 2 →+ AddCircle (1 : ℚ))
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
    (hC : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → IsPClassFormation p C inv)
    (hα : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → ∀ U : Subgroup G, IsOpen (U : Set G) → ∀ m : ℕ,
      Function.Bijective (alphaMap (inv U) (trivialZMod U (p ^ m)) 1 (by norm_num))) :
    Function.Bijective (alphaMap (invTop inv) (of G M) 1 (by norm_num)) := by
  sorry

end DiscreteMod

end SectionConjecture.Standard
