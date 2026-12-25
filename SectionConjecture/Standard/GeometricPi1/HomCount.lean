import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Finite quotients and numbers of homomorphisms

Two groups with the same finite number of homomorphisms to every finite group have the same finite
quotients (`exists_surjective_iff_of_card_hom_eq`).
-/

namespace SectionConjecture.Standard.GeometricPi1

open Function

/-- A homomorphism is a surjection onto its range. -/
noncomputable def homEquivSigma (Γ Q : Type) [Group Γ] [Group Q] :
    (Γ →* Q) ≃ Σ H : Subgroup Q, {f : Γ →* H // Surjective f} where
  toFun f := ⟨f.range, f.rangeRestrict, f.rangeRestrict_surjective⟩
  invFun x := x.1.subtype.comp x.2.1
  left_inv f := by ext; rfl
  right_inv := by
    rintro ⟨H, f, hf⟩
    have h : (H.subtype.comp f).range = H := by
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hf, ← MonoidHom.range_eq_map,
        Subgroup.range_subtype]
    have key : ∀ (H' : Subgroup Q) (h : H' = H) (f' : {f : Γ →* H' // Surjective f}),
        (∀ x, ((f'.1 x : H') : Q) = f x) →
          (⟨H', f'⟩ : Σ H : Subgroup Q, {f : Γ →* H // Surjective f}) = ⟨H, f, hf⟩ := by
      rintro _ rfl ⟨f', hf'⟩ h
      congr 2
      ext x
      exact h x
    exact key _ h _ fun x ↦ rfl

theorem card_surjective_eq {Γ Γ' : Type} [Group Γ] [Group Γ']
    (hfin : ∀ (G : Type) [Group G] [Finite G], Finite (Γ →* G))
    (hfin' : ∀ (G : Type) [Group G] [Finite G], Finite (Γ' →* G))
    (h : ∀ (G : Type) [Group G] [Finite G], Nat.card (Γ →* G) = Nat.card (Γ' →* G)) (n : ℕ) :
    ∀ (Q : Type) [Group Q] [Finite Q], Nat.card Q = n →
      Nat.card {f : Γ →* Q // Surjective f} = Nat.card {f : Γ' →* Q // Surjective f} := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q _ _ hQ
  have := Fintype.ofFinite (Subgroup Q)
  have := fun H : Subgroup Q ↦ hfin H
  have := fun H : Subgroup Q ↦ hfin' H
  have h1 := h Q
  have h3 : ∀ H ∈ (Finset.univ : Finset (Subgroup Q)).erase ⊤,
      Nat.card {f : Γ →* H // Surjective f} = Nat.card {f : Γ' →* H // Surjective f} := by
    intro H hH
    refine ih (Nat.card H) ?_ H rfl
    rw [← hQ]
    refine lt_of_le_of_ne (Subgroup.card_le_card_group H) fun h2 ↦ ?_
    exact (Finset.mem_erase.mp hH).1 (Subgroup.eq_top_of_card_eq H h2)
  rw [Nat.card_congr (homEquivSigma Γ Q), Nat.card_congr (homEquivSigma Γ' Q), Nat.card_sigma,
    Nat.card_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⊤ : Subgroup Q)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (⊤ : Subgroup Q)), Finset.sum_congr rfl h3] at h1
  have h2 := Nat.add_right_cancel h1
  let t : (⊤ : Subgroup Q) ≃* Q := Subgroup.topEquiv
  have e (Δ : Type) [Group Δ] : {f : Δ →* (⊤ : Subgroup Q) // Surjective f} ≃
      {f : Δ →* Q // Surjective f} :=
    { toFun f := ⟨t.toMonoidHom.comp f.1, t.surjective.comp f.2⟩
      invFun f := ⟨t.symm.toMonoidHom.comp f.1, t.symm.surjective.comp f.2⟩
      left_inv f := by ext; rfl
      right_inv f := by ext; rfl }
  rwa [Nat.card_congr (e Γ), Nat.card_congr (e Γ')] at h2

/-- Two groups with the same finite number of homomorphisms to every finite group have the same
finite quotients. -/
theorem exists_surjective_iff_of_card_hom_eq {Γ Γ' : Type} [Group Γ] [Group Γ']
    (hfin : ∀ (G : Type) [Group G] [Finite G], Finite (Γ →* G))
    (hfin' : ∀ (G : Type) [Group G] [Finite G], Finite (Γ' →* G))
    (h : ∀ (G : Type) [Group G] [Finite G], Nat.card (Γ →* G) = Nat.card (Γ' →* G))
    (Q : Type) [Group Q] [Finite Q] :
    (∃ f : Γ →* Q, Surjective f) ↔ ∃ f : Γ' →* Q, Surjective f := by
  have := hfin Q
  have := hfin' Q
  have h1 := card_surjective_eq hfin hfin' h _ Q rfl
  rw [← nonempty_subtype, ← nonempty_subtype, ← Finite.card_pos_iff, ← Finite.card_pos_iff, h1]

end SectionConjecture.Standard.GeometricPi1
