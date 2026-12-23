import SectionConjecture.LogBound.Construction.Programs

/-!
# Reversing the comparison in the coordinates of the second present

Lemma 22.2 (`lem:pivot`) and §23.7. For the reversed program
use the inverse identification of presents on its second
operand. Preservation of all directed calls gives the required
order isomorphism, translations and volume differences.
-/

namespace SectionConjecture.LogBound.Reverse

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel Schanuel.ShiftedLattice
open Volume Construction
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {X Y : Type*} [Lattice X] [Book X] [Lattice Y] [Book Y]

/-- A bijection preserving the entire call function on the
present. Absolute volumes can depend on the coordinates. -/
structure Change (X Y : Type*) [Lattice X] [Book X] [Lattice Y] [Book Y] where
  e : X ≃ Y
  calls : ∀ x y q, call (e x) (e y) q = call x y q

namespace Change

variable (c : Change X Y)

/-- A comparison to a translated point is the vanishing of a call. -/
theorem le (x y : X) (s : ℝ) :
    c.e y ≤ shift (c.e x) s ↔ y ≤ shift x s := by
  rw [← call_eq_zero, ← call_eq_zero, c.calls]

/-- The strike zero recovers the order. -/
def order : X ≃o Y where
  toEquiv := c.e
  map_rel_iff' := by
    intro x y
    simpa only [shift_zero] using c.le y x 0

/-- Surjectivity lets one test the two translates against
every point of the target. -/
theorem translate (x : X) (s : ℝ) : c.order (shift x s) = shift (c.order x) s := by
  apply le_antisymm
  · exact (c.le x (shift x s) s).mpr le_rfl
  · obtain ⟨z, hz⟩ := c.e.surjective (shift (c.e x) s)
    change shift (c.e x) s ≤ _
    conv => lhs; rw [← hz]
    exact c.order.monotone ((c.le x z s).mp hz.le)

/-- The difference of the two calls at zero is insensitive to
a simultaneous additive change of volume. -/
theorem volumes (x y : X) : vol (c.order x) - vol (c.order y) = vol x - vol y := by
  change vol (c.e x) - vol (c.e y) = _
  rw [← gap_sub_gap, ← gap_sub_gap x y, ← call_zero, ← call_zero (c.e x), c.calls, c.calls,
    call_zero, call_zero]

end Change

variable {n : ℕ} {F G : Operands.{1} n}

/-- If the native reverse program reads `(y, Q⁻¹x)`, its
transport by Q reads `(Qy, x)`. The transfer may vary with
the window, lift and marking. -/
def present (hs : G.R = F.R) (q : ∀ i, Change (G.X i) (F.X i))
    (hy : ∀ i, (q i).e (G.x i) = F.y i) (hx : ∀ i, G.y i = (q i).e.symm (F.x i)) :
    Present G F.reverse where
  scale := hs
  e i := (q i).order
  first := hy
  second i := by
    change (q i).e (G.y i) = F.x i
    rw [hx, Equiv.apply_symm_apply]
  translates i := (q i).translate
  volume i := (q i).volumes

end
end SectionConjecture.LogBound.Reverse
