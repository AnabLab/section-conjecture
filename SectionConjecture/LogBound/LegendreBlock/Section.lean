import SectionConjecture.LogBound.LegendreBlock.Integral
import SectionConjecture.LogBound.LegendreBlock.Spanning

/-!
# The integral identity and trace at the auxiliary section

The two parameters coincide at w = 1, but their markings can differ.
The entries of the integral transition matrix give the identity in
those coordinates. The inverse transpose gives the dual section.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock.Lines

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Groups Matrix Filter
open scoped Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {c : E}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {a : Pair c}
    (l : Lines P a) (aux : ∀ t, P.aux t = 1)

include aux in
theorem agree (x : P.Y) (hx : x ∈ P.landing) :
    (line E).H.loc (a.x₁.lift (l.mark x)) = (line E).H.loc (a.x₂.lift (l.mark x)) := by
  apply loc_of_eq
  have hw : (chart c).U.eval (l.mark x) ((chart c).open.X none) = 1 := by
    change (chart c).open.coord ((chart c).U.loc (l.mark x)) none = _
    rw [l.agrees, l.place]
    exact (show P.z x = P.aux (P.base x) from hx).trans (aux _)
  have hy : (chart c).U.eval (l.mark x) ((chart c).open.X (some ())) ≠ 0 := by
    change (chart c).open.coord ((chart c).U.loc (l.mark x)) (some ()) ≠ _
    rw [l.agrees, l.place]
    exact l.ynz _
  rw [a.coord₁, a.coord₂, hw]
  simp [hy, add_sub_cancel]

theorem overlaps (x z : P.Y) (p : P.co x = P.co z) :
    (chart c).U.loc (l.mark x) = (chart c).U.loc (l.mark z) := by
  rw [l.agrees, l.agrees, show P.loc x = P.loc z from Subtype.ext p]

/-- One integral matrix in each fibre over the auxiliary section. -/
def sectionZ (x : P.Y) (hx : x ∈ P.landing) : GL Ix ℤ :=
  changeZ a.model.ok _ _ (l.agree aux x hx)

/-- The displayed change is the original one on the Hom coefficient. -/
def move (x z : P.Y) (p : P.co x = P.co z) : GL (Ix × Ix) ℤ :=
  changeZ (hom_good _ a.x₁ a.x₂ a.model.ok) _ _ (l.overlaps x z p)

theorem factor_move (x z : P.Y) (p : P.co x = P.co z) :
    let M (f : Pass (chart c).U (line E).H) :=
      changeZ a.model.ok _ _ (f.overlaps (l.overlaps x z p))
    l.move x z p = glTens (M a.x₂, glDual (M a.x₁)) := by
  intro M
  apply injectiveQ
  unfold move M
  rw [changeQ, map_glTens, map_glDual, changeQ, changeQ]
  rfl

/-- Dualization acts on both sides of the transition matrix. -/
def orient {n : Type} [Fintype n] [DecidableEq n] (hot : Bool) (M : GL n ℤ) :=
  if hot then glDual M else M

def note (hot : Bool) (x : P.Y) (hx : x ∈ P.landing) (p : Ix × Ix) : ℤ :=
  (orient hot (l.sectionZ aux x hx)).val p.1 p.2

theorem note_move (hot : Bool) (x z : P.Y) (p : P.co x = P.co z)
    (hx : x ∈ P.landing) (hz : z ∈ P.landing) :
    l.note aux hot z hz = (orient hot (l.move x z p)).val *ᵥ l.note aux hot x hx := by
  let M (f : Pass (chart c).U (line E).H) :=
    changeZ a.model.ok _ _ (f.overlaps (l.overlaps x z p))
  have eq : l.sectionZ aux z hz = M a.x₂ * l.sectionZ aux x hx * (M a.x₁)⁻¹ := by
    apply (eq_mul_inv_iff_mul_eq).mpr
    unfold sectionZ M
    rw [← change_trans, ← change_trans]
  have change : orient hot (l.move x z p) =
      glTens (orient hot (M a.x₂), glDual (orient hot (M a.x₁))) := by
    rw [l.factor_move]
    cases hot <;> rfl
  unfold note
  rw [change, acting, eq]
  cases hot
  · rfl
  · simp only [orient, ite_true, map_mul, map_inv]

theorem note_ne (hot : Bool) (x : P.Y) (hx : x ∈ P.landing) :
    l.note aux hot x hx ≠ 0 := by
  intro h
  apply (orient hot (l.sectionZ aux x hx)).ne_zero
  exact Matrix.ext fun i j => congrFun h (i,j)

end
end SectionConjecture.LogBound.LegendreBlock.Lines
