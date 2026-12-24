import Mathlib

/-!
# Cancellation in a finite semisimple module

A map from `A` to `A × B` can be killed by a surjection to `B` when `A` is a
finite module over a semisimple ring. The proof splits off one simple summand
at a time. We apply this to two vectors over a rational group algebra.
-/

namespace SectionConjecture.Standard

section

open LinearMap

variable {R A B : Type} [Ring R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

private theorem exists_killing_of_equiv {A' : Type} [AddCommGroup A'] [Module R A']
    (e : A ≃ₗ[R] A')
    (h : ∀ f : A' →ₗ[R] A' × B, ∃ g : A' × B →ₗ[R] B,
      Function.Surjective g ∧ ∀ x, g (f x) = 0)
    (f : A →ₗ[R] A × B) : ∃ g : A × B →ₗ[R] B,
      Function.Surjective g ∧ ∀ x, g (f x) = 0 := by
  let e' := e.prodCongr (LinearEquiv.refl R B)
  obtain ⟨g, hg, hgf⟩ := h (e'.toLinearMap.comp (f.comp e.symm.toLinearMap))
  refine ⟨g.comp e'.toLinearMap, hg.comp e'.surjective, fun x => ?_⟩
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    using hgf (e x)

private theorem exists_killing_of_simple [IsSimpleModule R A] [IsSemisimpleModule R B]
    (f : A →ₗ[R] A × B) : ∃ g : A × B →ₗ[R] B,
      Function.Surjective g ∧ ∀ x, g (f x) = 0 := by
  let a := (fst R A B).comp f
  let b := (snd R A B).comp f
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact ⟨snd R A B, fun y => ⟨(0, y), rfl⟩, fun x => DFunLike.congr_fun hb x⟩
    · obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property b
        (injective_of_ne_zero hb) (LinearMap.id : A →ₗ[R] A)
      let g := snd R A B + b.comp (fst R A B - r.comp (snd R A B))
      refine ⟨g, fun y => ⟨(r y, y), ?_⟩, fun x => ?_⟩
      · change y + b (r y - r y) = y
        rw [sub_self, map_zero, add_zero]
      · change b x + b (a x - r (b x)) = 0
        have hax : a x = 0 := DFunLike.congr_fun ha x
        have hrx : r (b x) = x := DFunLike.congr_fun hr x
        rw [hax, hrx, zero_sub, map_neg, add_neg_cancel]
  · let e := LinearEquiv.ofBijective a (bijective_of_ne_zero ha)
    let g := snd R A B - b.comp (e.symm.toLinearMap.comp (fst R A B))
    refine ⟨g, fun y => ⟨(0, y), ?_⟩, fun x => ?_⟩
    · change y - b (e.symm 0) = y
      rw [map_zero, map_zero, sub_zero]
    · change b x - b (e.symm (e x)) = 0
      rw [LinearEquiv.symm_apply_apply, sub_self]

private theorem exists_killing_of_prod {U V : Type} [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] [IsSimpleModule R U] [IsSemisimpleRing R]
    (ih : ∀ f : V →ₗ[R] V × B, ∃ g : V × B →ₗ[R] B,
      Function.Surjective g ∧ ∀ x, g (f x) = 0)
    (f : U × V →ₗ[R] (U × V) × B) : ∃ g : (U × V) × B →ₗ[R] B,
      Function.Surjective g ∧ ∀ x, g (f x) = 0 := by
  let e := LinearEquiv.prodAssoc R U V B
  let F := e.toLinearMap.comp f
  obtain ⟨g, hg, hgu⟩ := exists_killing_of_simple (F.comp (inl R U V))
  obtain ⟨h, hh, hhv⟩ := ih (g.comp (F.comp (inr R U V)))
  refine ⟨h.comp (g.comp e.toLinearMap), hh.comp (hg.comp e.surjective), ?_⟩
  rintro ⟨u, v⟩
  change (h.comp (g.comp F)) (u, v) = 0
  have hsum : (u, v) = inl R U V u + inr R U V v := by simp
  rw [hsum, map_add]
  change h (g (F (inl R U V u))) + h (g (F (inr R U V v))) = 0
  rw [show g (F (inl R U V u)) = 0 from hgu u, map_zero, zero_add]
  exact hhv v

/-- A map from a finite module over a semisimple ring into its direct sum with another module
can be killed by a surjection from that sum onto the second module. -/
theorem exists_linear_surjection_killing [IsSemisimpleRing R] [Module.Finite R A]
    (f : A →ₗ[R] A × B) : ∃ g : A × B →ₗ[R] B,
      Function.Surjective g ∧ ∀ x, g (f x) = 0 := by
  suffices h : ∀ (N : Submodule R A) (f : N →ₗ[R] N × B),
      ∃ g : N × B →ₗ[R] B, Function.Surjective g ∧ ∀ x, g (f x) = 0 from
    exists_killing_of_equiv Submodule.topEquiv.symm (h ⊤) f
  intro N
  refine wellFounded_lt.induction (C := fun P : Submodule R A =>
    ∀ f : P →ₗ[R] P × B, ∃ g : P × B →ₗ[R] B,
      Function.Surjective g ∧ ∀ x, g (f x) = 0) N ?_
  intro P ih f
  by_cases hP : P = ⊥
  · subst P
    refine ⟨snd R (⊥ : Submodule R A) B, fun y => ⟨(0, y), rfl⟩, fun x => ?_⟩
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  · have : Nontrivial P := P.nontrivial_iff_ne_bot.mpr hP
    obtain ⟨U, hU⟩ := IsSemisimpleModule.exists_simple_submodule R P
    obtain ⟨V, hV⟩ := exists_isCompl U
    have hVlt : V < ⊤ := by
      refine lt_top_iff_ne_top.mpr fun hVtop => ?_
      have hUbot : U = ⊥ := by simpa [hVtop] using hV.disjoint
      exact (U.nontrivial_iff_ne_bot.mp (IsSimpleModule.nontrivial R U)) hUbot
    have hlt : V.map P.subtype < P := by
      simpa only [Submodule.map_top, Submodule.range_subtype] using
        Submodule.map_strictMono_of_injective P.subtype_injective hVlt
    exact exists_killing_of_equiv (Submodule.prodEquivOfIsCompl U V hV).symm
      (exists_killing_of_prod (exists_killing_of_equiv (P.equivSubtypeMap V) (ih _ hlt))) f

end

/-- Two prescribed vectors in a free module on the surface generators may be killed
while retaining a free quotient of rank `2 * g - 2` over a semisimple ring. -/
theorem exists_projection_killing_pair {R : Type} [Ring R] [IsSemisimpleRing R] (g : ℕ)
    (x y : (Fin g ⊕ Fin g) → R) :
    ∃ P : ((Fin g ⊕ Fin g) → R) →ₗ[R] (Fin (2 * g - 2) → R),
      Function.Surjective P ∧ P x = 0 ∧ P y = 0 := by
  classical
  by_cases hg : g = 0
  · subst g
    exact ⟨0, fun z ↦ ⟨0, funext fun i ↦ Fin.elim0 i⟩, rfl, rfl⟩
  let e : (Fin g ⊕ Fin g) ≃ (Fin 2 ⊕ Fin (2 * g - 2)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  let a := (LinearEquiv.piCongrLeft R (fun _ : Fin 2 ⊕ Fin (2 * g - 2) ↦ R) e).trans
    (LinearEquiv.sumPiEquivProdPi R (Fin 2) (Fin (2 * g - 2)) (fun _ ↦ R))
  let f : (Fin 2 → R) →ₗ[R] ((Fin 2 → R) × (Fin (2 * g - 2) → R)) :=
    ((LinearMap.toSpanSingleton R _ (a x)).comp (LinearMap.proj 0)) +
    ((LinearMap.toSpanSingleton R _ (a y)).comp (LinearMap.proj 1))
  obtain ⟨P, hp, hP⟩ := exists_linear_surjection_killing f
  refine ⟨P.comp a.toLinearMap, hp.comp a.surjective, ?_, ?_⟩
  · simpa [f, LinearMap.toSpanSingleton_apply, Pi.single_apply] using hP (Pi.single 0 1)
  · simpa [f, LinearMap.toSpanSingleton_apply, Pi.single_apply] using hP (Pi.single 1 1)

end SectionConjecture.Standard
