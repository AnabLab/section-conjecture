import SectionConjecture.LogBound.Markings.Transport

/-!
# The action on records in Proposition 12.1

Write the point indexed by z as r - b(z). With this sign convention
the left action of g on zero is exactly the displacement of the
conjugate by g⁻¹, expressed in the conjugate basis. This is the
opposite action used by `Marking.Component`.
-/

namespace SectionConjecture.LogBound.Marking

noncomputable section

variable {h n : ℕ} {A Γ : Type} [AddCommGroup A] [Group Γ]
  {ρ : Γ →* AddMonoid.End A}

/-- Reference division and basis, with the undivided point fixed. -/
structure Frame (h n : ℕ) (ρ : Γ →* AddMonoid.End A) where
  r : A
  b : Basis h n A
  fixed : ∀ g : Γ, ρ g (n • r) = n • r

namespace Frame

variable (D : Frame h n ρ)

/-- Record coordinates on the division fiber. -/
def atRecord (z : Records h n) := D.r - D.b.map z

theorem origin : D.atRecord 0 = D.r := by rw [atRecord, map_zero, sub_zero]

theorem injective : Function.Injective D.atRecord :=
  fun _ _ h => D.b.inj (sub_right_inj.mp h)

theorem projects (z : Records h n) : n • D.atRecord z = n • D.r := by
  rw [atRecord, smul_sub, D.b.annihilated, sub_zero]

private theorem permutes (g : Γ) (z : Records h n) :
    ∃ w, D.atRecord w = ρ g (D.atRecord z) := by
  have ht : n • (D.r - ρ g (D.atRecord z)) = 0 := by
    rw [smul_sub, ← map_nsmul, D.projects, D.fixed, sub_self]
  obtain ⟨w, hw⟩ := D.b.onto _ ht
  exact ⟨w, by rw [atRecord, hw, sub_sub_cancel]⟩

private def move (g : Γ) (z : Records h n) := (D.permutes g z).choose

private theorem eval_move (g : Γ) (z : Records h n) :
    D.atRecord (D.move g z) = ρ g (D.atRecord z) := (D.permutes g z).choose_spec

private theorem compose (g g' : Γ) (x : A) : ρ g (ρ g' x) = ρ (g * g') x := by
  rw [map_mul]
  rfl

private theorem cancel (g : Γ) (z : Records h n) : D.move g⁻¹ (D.move g z) = z := by
  apply D.injective
  rw [D.eval_move, D.eval_move, compose, inv_mul_cancel, map_one, AddMonoid.End.one_apply]

/-- Left action on the labels of the entire division fiber. -/
def perm : Γ →* Equiv.Perm (Records h n) where
  toFun g := {
    toFun := D.move g
    invFun := D.move g⁻¹
    left_inv := D.cancel g
    right_inv z := by simpa only [inv_inv] using D.cancel g⁻¹ z
  }
  map_one' := by
    apply Equiv.Perm.ext
    intro z
    change D.move 1 z = z
    apply D.injective
    rw [D.eval_move, map_one, AddMonoid.End.one_apply]
  map_mul' g g' := by
    apply Equiv.Perm.ext
    intro z
    change D.move (g * g') z = D.move g (D.move g' z)
    apply D.injective
    rw [D.eval_move, D.eval_move, D.eval_move, compose]

theorem eval_perm (g : Γ) (z : Records h n) :
    D.atRecord (D.perm g z) = ρ g (D.atRecord z) := D.eval_move g z

/-- The reference point and the basis are recovered from the action
on the fiber. -/
theorem perm_eq (g g' : Γ) : D.perm g = D.perm g' ↔
    ρ g D.r = ρ g' D.r ∧ ∀ z, ρ g (D.b.map z) = ρ g' (D.b.map z) := by
  have he (h : D.perm g = D.perm g') (z) :
      ρ g (D.atRecord z) = ρ g' (D.atRecord z) := by rw [← D.eval_perm, h, D.eval_perm]
  constructor
  · intro h
    have hr := he h 0
    rw [D.origin] at hr
    refine ⟨hr, fun z => ?_⟩
    have ht := he h z
    rw [atRecord, map_sub, map_sub, hr] at ht
    exact sub_right_inj.mp ht
  · rintro ⟨hr, hb⟩
    apply Equiv.Perm.ext
    intro z
    apply D.injective
    rw [D.eval_perm, D.eval_perm, atRecord, map_sub, map_sub, hr, hb]

/-- The offset of the conjugate in its own basis. -/
theorem displacement (g : Γ) :
    ρ g⁻¹ D.r = D.r + ρ g⁻¹ (D.b.map (D.perm g 0)) := by
  have h := congrArg (ρ g⁻¹) (D.eval_perm g 0)
  rw [D.origin, compose, inv_mul_cancel, map_one, AddMonoid.End.one_apply, atRecord, map_sub] at h
  exact sub_eq_iff_eq_add.mp h

end Frame

end
end SectionConjecture.LogBound.Marking
