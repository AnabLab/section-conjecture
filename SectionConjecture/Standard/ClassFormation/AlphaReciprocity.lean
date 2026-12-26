import SectionConjecture.Standard.ClassFormation.AlphaCarry
import TauCeti.Algebra.Module.CharacterModule

/-!
# A reciprocity criterion for the bijectivity of `α¹(G, ℤ/n)`

Let `M` be a discrete `G`-module with `H¹(G, M) = 0` and let `ι : H²(G, M) → ℚ/ℤ`. Milne's map
`α¹(G, ℤ/n) : Ext¹_G(ℤ/n, M) → Hom(H¹(G, ℤ/n), ℚ/ℤ)` is bijective as soon as there is a
reciprocity map with the expected properties. Precisely, suppose:

* the invariants `M^G` are the image of a group `A`, by `π : A → M`;
* `r : A → Q` is a surjection onto a finite abelian group;
* `ψ` assigns to each `y ∈ H¹(G, ℤ/n)` a character `ψ_y` of `Q`, injectively in `y`, and the
  characters `ψ_y` separate the points of `Q`;
* the **character formula** `ι((y ∘ e) ∘ π a) = ψ_y(r a)` holds, where `e ∈ Ext¹_G(ℤ/n, ℤ)` is the
  class of `0 → ℤ → ℤ → ℤ/n → 0`;
* `π (ker r) ⊆ n · π(A)`.

Then `α¹(G, ℤ/n)` is bijective (`bijective_alphaMap_one_of_reciprocity`).

The proof uses `Ext¹_G(ℤ/n, M) = M^G / n` and `α¹(e ∘ a)(y) = ι((y ∘ e) ∘ a)` from
`AlphaCarry.lean`. For surjectivity it also uses the duality of finite abelian groups: a
character of `H¹(G, ℤ/n)` is `y ↦ ψ_y(q)` for some `q ∈ Q`. This comes from counting, using
`|Hom(X, ℚ/ℤ)| = |X|` for finite `X` (TauCeti's `natCard_characterModule`).

In the application to the `S`-idèle classes (Milne, *Arithmetic Duality Theorems*, 2nd ed.,
Chapter I, Lemma 4.5), `G` is an open subgroup `U` of `G_S` with fixed field `L`. Then `A` is the
idèle class group `C_L`, `π` is the projection onto `C_S(L)`, and `Q` is the Galois group of the
maximal abelian extension of `L` of exponent `n` inside `K_S`. The map `r` is the Artin map, and
the condition on its kernel is the existence theorem.
-/

noncomputable section

namespace SectionConjecture.Standard.DiscreteMod

open CategoryTheory Abelian AlphaCarry

universe u

/-- **Duality of finite abelian groups, in the form used for `α¹`.** Let `j : X → Hom(Q, ℚ/ℤ)` be
injective, with `Q` finite, and suppose that the characters `j x` separate the points of `Q`. Then
every character of `X` is `x ↦ j x q` for some `q ∈ Q`. -/
theorem exists_apply_eq_of_injective {X Q : Type*} [AddCommGroup X] [AddCommGroup Q] [Finite Q]
    (j : X →+ CharacterModule Q) (hj : Function.Injective j)
    (hsep : ∀ q : Q, (∀ x : X, j x q = 0) → q = 0) (φ : CharacterModule X) :
    ∃ q : Q, ∀ x : X, j x q = φ x := by
  have : Finite X := Finite.of_injective j hj
  let ev : Q →+ CharacterModule X := AddMonoidHom.flip (j : X →+ Q →+ AddCircle (1 : ℚ))
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    exact fun q hq ↦ hsep q fun x ↦ DFunLike.congr_fun hq x
  have hcard : Nat.card (CharacterModule X) ≤ Nat.card Q := by
    rw [TauCeti.natCard_characterModule]
    exact (Nat.card_le_card_of_injective j hj).trans (TauCeti.natCard_characterModule Q).le
  obtain ⟨q, hq⟩ := (hev.bijective_of_nat_card_le hcard).2 φ
  exact ⟨q, fun x ↦ DFunLike.congr_fun hq x⟩

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- Every class in `Ext⁰_G(ℤ, M) = Hom_G(ℤ, M)` is `1 ↦ a` for an invariant `a ∈ M^G`. -/
theorem exists_mk₀_pointHom_eq (b : Ext (trivialZ G) (of G M) 0) :
    ∃ (a : M) (ha : ∀ g : G, g • a = a), Ext.mk₀ (ofHom (pointHom M a ha)) = b := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 b
  refine ⟨evalOne f, evalOne_invariant f, congrArg Ext.mk₀ ?_⟩
  refine (smooth G).ι.map_injective (Rep.hom_ext ?_)
  refine DFunLike.ext _ _ fun k ↦ ?_
  have hk : k = k.down • (ULift.up 1 : ULift.{u} ℤ) := ULift.ext _ _ (by simp)
  change k.down • evalOne f = f.hom.hom k
  conv_rhs => rw [hk]
  rw [map_zsmul]
  rfl

/-- The class `1 ↦ n • a` is `n` times the class `1 ↦ a`. -/
theorem mk₀_pointHom_nsmul (n : ℕ) (a : M) (ha : ∀ g : G, g • a = a)
    (hna : ∀ g : G, g • (n • a) = n • a) :
    (Ext.mk₀ (ofHom (pointHom M (n • a) hna)) : Ext (trivialZ G) (of G M) 0) =
      n • Ext.mk₀ (ofHom (pointHom M a ha)) := by
  refine Eq.trans ?_ (map_nsmul Ext.addEquiv₀.symm n (ofHom (pointHom M a ha)))
  refine congrArg Ext.mk₀ ((smooth G).ι.map_injective (Rep.hom_ext ?_))
  refine DFunLike.ext _ _ fun k ↦ ?_
  change k.down • (n • a) = (n • ofHom (pointHom M a ha)).hom.hom k
  rw [smul_comm]
  rfl

variable (n : ℕ) [NeZero n]

/-- **A reciprocity criterion for `α¹(G, ℤ/n)`.** Let `H¹(G, M) = 0`. Suppose that `π : A → M`
maps onto the invariants `M^G`, that `r : A → Q` is a surjection onto a finite abelian group, and
that the characters `ψ_y` of `Q`, for `y ∈ H¹(G, ℤ/n)`, depend injectively on `y` and separate the
points of `Q`. If the character formula `ι((y ∘ e) ∘ π a) = ψ_y(r a)` holds and `π` maps `ker r`
into `n · π(A)`, then `α¹(G, ℤ/n)` is bijective. -/
theorem bijective_alphaMap_one_of_reciprocity
    (ι : Ext (trivialZ G) (of G M) 2 →+ AddCircle (1 : ℚ))
    (h₁ : Subsingleton (Ext (trivialZ G) (of G M) 1))
    {A Q : Type*} [AddCommGroup A] [AddCommGroup Q] [Finite Q]
    (π : A →+ M) (hπ : ∀ (a : A) (g : G), g • π a = π a)
    (hπ_surj : ∀ m : M, (∀ g : G, g • m = m) → ∃ a : A, π a = m)
    (r : A →+ Q) (hr : Function.Surjective r)
    (ψ : Ext (trivialZ G) (trivialZMod G n) 1 → CharacterModule Q)
    (hψ_inj : Function.Injective ψ) (hψ_sep : ∀ q : Q, (∀ y, ψ y q = 0) → q = 0)
    (hker : ∀ a : A, r a = 0 → ∃ a' : A, π a = n • π a')
    (hform : ∀ (y : Ext (trivialZ G) (trivialZMod G n) 1) (a : A),
      ι ((y.comp (cyclicClass n) (by norm_num : 1 + 1 = 2)).comp
        (Ext.mk₀ (ofHom (pointHom M (π a) (hπ a)))) (add_zero 2)) = ψ y (r a)) :
    Function.Bijective (alphaMap ι (trivialZMod G n) 1 (by norm_num)) := by
  set α := alphaMap ι (trivialZMod G n) 1 (by norm_num)
  let cls : A → Ext (trivialZMod G n) (of G M) 1 := fun a ↦
    (cyclicClass n).comp (Ext.mk₀ (ofHom (pointHom M (π a) (hπ a)))) (add_zero 1)
  have hcls : ∀ x, ∃ a : A, cls a = x := by
    intro x
    obtain ⟨b, rfl⟩ := exists_cyclicClass_comp_eq n h₁ x
    obtain ⟨m, hm, rfl⟩ := exists_mk₀_pointHom_eq M b
    obtain ⟨a, rfl⟩ := hπ_surj m hm
    exact ⟨a, rfl⟩
  have hα : ∀ a y, α (cls a) y = ψ y (r a) := fun a y ↦
    (alphaMap_cyclicClass_comp n ι _ y).trans (hform y a)
  let j : Ext (trivialZ G) (trivialZMod G n) 1 →+ CharacterModule Q :=
    { toFun := ψ
      map_zero' := DFunLike.ext _ _ fun q ↦ by
        obtain ⟨a, rfl⟩ := hr q
        rw [← hα, map_zero]
        rfl
      map_add' := fun y y' ↦ DFunLike.ext _ _ fun q ↦ by
        obtain ⟨a, rfl⟩ := hr q
        rw [← hα, map_add]
        exact congrArg₂ (· + ·) (hα a y) (hα a y') }
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := hcls x
    have hra : r a = 0 := hψ_sep _ fun y ↦ by
      rw [← hα a y, hx]
      rfl
    obtain ⟨a', ha'⟩ := hker a hra
    refine (cyclicClass_comp_eq_zero_iff n _).2 ⟨Ext.mk₀ (ofHom (pointHom M (π a') (hπ a'))), ?_⟩
    refine (mk₀_pointHom_nsmul M n (π a') (hπ a') (fun g ↦ by rw [← ha', hπ])).symm.trans ?_
    congr 3
    exact ha'.symm
  · intro φ
    obtain ⟨q, hq⟩ := exists_apply_eq_of_injective j hψ_inj hψ_sep φ
    obtain ⟨a, rfl⟩ := hr q
    exact ⟨cls a, DFunLike.ext _ _ fun y ↦ (hα a y).trans (hq y)⟩

end SectionConjecture.Standard.DiscreteMod
