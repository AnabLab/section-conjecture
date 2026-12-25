import SectionConjecture.LogBound.PathLifts.Long
import SectionConjecture.LogBound.Extension.Sections

/-!
# Lifting divisions through the vector extension

Lemma 14.1 and equation (12.5). Work over the given field
and lift the specified projected root.
-/

namespace SectionConjecture.LogBound.PathLifts

noncomputable section

open SAV AV Vertical Marking PathCoordinates
variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]
  {G : AbVar k} {r h n : ℕ} (V : Family G r)

/-- The extension is surjective on points over any field,
using a section on a chart containing the point. -/
theorem onto (P : G.Point L) : ∃ Y : V.B L, V.π L Y = P := by
  obtain ⟨C, f, rfl⟩ := AV.exists_chart P
  obtain ⟨s⟩ := V.exists_section C
  exact ⟨V.map f s.val, s.at_point f⟩

variable [CharZero L] (hn : 0 < n)

include hn in
/-- Projection is injective in each fibre of multiplication
by a positive integer. -/
theorem unique {X Y : V.B L} (hp : V.π L X = V.π L Y) (he : n • X = n • Y) :
    X = Y := by
  obtain ⟨v, hv⟩ := (V.kernel (X - Y)).mp (by rw [map_sub, hp, sub_self])
  have hn' : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h : n • v = 0 := V.injective L (by rw [map_nsmul, hv, smul_sub, he, sub_self, map_zero])
  have hz : v = 0 := by
    funext j
    exact (mul_eq_zero.mp (show (n : L) * v j = 0 by
      rw [← nsmul_eq_mul]
      exact congrFun h j)).resolve_left hn'
  rw [hz, map_zero] at hv
  exact sub_eq_zero.mp hv.symm

include hn in
/-- The division cover over the extension is the pullback of
the one over the abelian variety. Fixing a projected root fixes
a unique lifted root by division in the vector kernel. -/
theorem lift (Y : V.B L) (P : G.Point L) (hp : n • P = V.π L Y) :
    ∃! X : V.B L, V.π L X = P ∧ n • X = Y := by
  obtain ⟨X, hx⟩ := onto V P
  obtain ⟨v, hv⟩ := (V.kernel (Y - n • X)).mp
    (by rw [map_sub, map_nsmul, hx, hp, sub_self])
  let w : Fin r → L := fun i => v i / n
  have hw : n • w = v := by
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  have h₁ : V.π L (X + V.ι L w) = P := by rw [map_add, hx, V.project_vector, add_zero]
  have h₂ : n • (X + V.ι L w) = Y := by
    rw [smul_add, ← map_nsmul, hw, hv, add_sub_cancel]
  exact ⟨_, ⟨h₁, h₂⟩, fun _ h =>
    unique V hn (h.1.trans h₁.symm) (h.2.trans h₂.symm)⟩

end
end SectionConjecture.LogBound.PathLifts
