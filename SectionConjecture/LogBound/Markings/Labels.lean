import SectionConjecture.LogBound.Markings.Action

/-!
# Labels of the split lifts in Proposition 12.1

Track the separate action on the root of unity as the character χ.
It counts towards the degree. Attainment of a record imposes no
condition on this character, so only the action on the division
fiber is needed for the Kummer lower bound.
-/

namespace SectionConjecture.LogBound.Marking

noncomputable section

variable {h n : ℕ} {A Γ : Type} [AddCommGroup A] [Group Γ]
  {ρ : Γ →* AddMonoid.End A}

namespace Frame

variable {Z : Type} [Group Z] (D : Frame h n ρ) (χ : Γ →* Z)

/-- Image of the action on all labels and the additional marking. -/
def group := (D.perm.prod χ).range

instance : Group (D.group χ) := inferInstanceAs (Group (D.perm.prod χ).range)

instance [Finite Z] [NeZero n] : Finite (D.group χ) :=
  inferInstanceAs (Finite (D.perm.prod χ).range)

instance : MulAction (D.group χ) (Records h n) :=
  MulAction.compHom (Records h n) ((MonoidHom.fst _ _).comp (D.perm.prod χ).range.subtype)

/-- Label of the lift obtained by acting by g⁻¹. -/
def label : Γ →* D.group χ := (D.perm.prod χ).rangeRestrict

theorem onto : Function.Surjective (D.label χ) :=
  (D.perm.prod χ).rangeRestrict_surjective

theorem label_smul (g : Γ) (z : Records h n) : D.label χ g • z = D.perm g z := rfl

theorem label_eq (g g' : Γ) : D.label χ g = D.label χ g' ↔
    (ρ g D.r = ρ g' D.r ∧ ∀ z, ρ g (D.b.map z) = ρ g' (D.b.map z)) ∧ χ g = χ g' := by
  rw [← D.perm_eq]
  change (D.perm.prod χ).rangeRestrict g = (D.perm.prod χ).rangeRestrict g' ↔ _
  exact Subtype.ext_iff.trans Prod.ext_iff

theorem inverse_eq (g g' : Γ) : D.label χ g = D.label χ g' ↔
    (ρ g⁻¹ D.r = ρ g'⁻¹ D.r ∧ ∀ z, ρ g⁻¹ (D.b.map z) = ρ g'⁻¹ (D.b.map z)) ∧
      χ g⁻¹ = χ g'⁻¹ := by
  rw [← D.label_eq, map_inv, map_inv, inv_inj]

/-- A translation need not fix the additional marking to give the
desired element of the orbit of zero. -/
theorem attainable (z : Records h n) (g : Γ) (hg : ρ g D.r = D.r + D.b.map z)
    (hb : ∀ w, ρ g (D.b.map w) = D.b.map w) :
    z ∈ MulAction.orbit (D.group χ) (0 : Records h n) := by
  refine ⟨D.label χ g⁻¹, ?_⟩
  have he := D.displacement g⁻¹
  rw [inv_inv, hg, hb] at he
  exact D.b.inj (add_left_cancel he).symm

/-- The intrinsic record formula in every conjugate basis. -/
theorem record (g : Γ) :
    ρ g⁻¹ D.r = D.r + ρ g⁻¹ (D.b.map (D.label χ g • 0)) :=
  D.displacement g

end Frame

end
end SectionConjecture.LogBound.Marking
