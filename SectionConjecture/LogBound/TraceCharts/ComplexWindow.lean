import SectionConjecture.LogBound.FullRows.Marked
import SectionConjecture.LogBound.InternalSheets.Control
import SectionConjecture.LogBound.TraceCharts.ComplexLeaf

/-!
# The complex window at a point of the cover and its bounds

Lemma 22.4, trmean 190–237, trmark 193–220 and 468–482, for `hb` of
`SignedSamples.fibre_of_gates`. At a complex point of the cover, the window `F.W y` is built over
`ℂ` with the data of `InternalSheets.SheetRow.Evaluates`, in the plain port numbering `r`
(`complexWindow`):
* the gate of a point atom is its complex leaf gate (`leafUnit`), the gate of a reference is its
  preparation permutation, and the base is ungated (`complexAtom`);
* the projections are onto the future and onto the present and the future;
* the floors are `C₁` and `C₂ − q`.
Neither last gate occurs.

`bounds_complexWindow` gives `InternalSheets.Bounds` of this window from bounds on the point gates
and their inverses (`op_leafUnit`, `op_leafUnit_inv`), the wire bound and the shifts of the
columns. The permutations, the identity and the projections have operator norm at most one.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel.ThermalPrice VolumeComparison Groups
open Tensor Schanuel Schanuel.Presentation Scored Stack Pivot InternalSheets FullRows
open Matrix
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X} {t : ℝ} {I J : Type}
  {A C : Branch (Atom I J)}

/-- The gates of the atoms over `ℂ`: the given gate of a point, the preparation permutation of a
reference, and `1` for the base, as in `FullRows.atomGate`. -/
def complexAtom (point : I → (Matrix B.Leg B.Leg ℂ)ˣ) (perm : J → Equiv.Perm B.Leg) :
    Atom I J → (Matrix B.Leg B.Leg ℂ)ˣ
  | .point i => point i
  | .ref j => glPerm ℂ (perm j)
  | .base => 1

/-- **The complex window** with point gates `point`, preparation permutations `perm`, the plain
port numbering `r`, the present and future ports and the floors `C₁`, `C₂ − q`. -/
def complexWindow (point : I → (Matrix B.Leg B.Leg ℂ)ˣ) (perm : J → Equiv.Perm B.Leg)
    (r : X ≃ B.Leg) (present future : Set B.Leg) (C₁ C₂ q : ℝ) : Stack.Window B t A C where
  V c := glReindex r.symm (complexAtom point perm c)
  P b := (if b then proj ℂ (present ∪ future) else proj ℂ future).submatrix r r
  floor b := if b then C₂ - q else C₁

/-- A coordinate projection has operator norm at most one. -/
theorem op_proj {P : Type} [Fintype P] [DecidableEq P] (S : Set P) [DecidablePred (· ∈ S)] :
    Op (proj ℂ S) 1 :=
  Op.diagonal _ zero_le_one fun x => by split_ifs <;> simp

variable (point : I → (Matrix B.Leg B.Leg ℂ)ˣ) (perm : J → Equiv.Perm B.Leg) (r : X ≃ B.Leg)
  (present future : Set B.Leg) (C₁ C₂ q : ℝ)

theorem complexWindow_V (c : Atom I J) :
    ((complexWindow (t := t) (A := A) (C := C) point perm r present future C₁ C₂ q).V c).val =
      (complexAtom point perm c).val.submatrix r r :=
  rfl

/-- **The bounds of the complex window.** If the point gates and their inverses have operator
norm at most `Γ ≥ 1`, the wire at most `ω`, and the shifts of the leaves and both floors divided
by the temperature are at most `σ` in absolute value, the window has `InternalSheets.Bounds`. -/
theorem bounds_complexWindow {Γ ω σ : ℝ} (hΓ : 1 ≤ Γ) (hp : ∀ i, Op (point i).val Γ)
    (hpi : ∀ i, Op (point i)⁻¹.val Γ) (hw : Op B.W.gen.mat ω)
    (hl : ∀ l, |(Window.labels A C l).2 / t| ≤ σ) (h₁ : |C₁ / t| ≤ σ)
    (h₂ : |(C₂ - q) / t| ≤ σ) :
    Bounds (complexWindow (t := t) (A := A) (C := C) point perm r present future C₁ C₂ q)
      Γ ω σ := by
  have hatom (c : Atom I J) : Op (complexAtom point perm c).val Γ := by
    cases c with
    | point i => exact hp i
    | ref j => exact (op_glPerm (perm j)).mono hΓ
    | base => exact Op.one.mono hΓ
  have hatom' (c : Atom I J) : Op (complexAtom point perm c)⁻¹.val Γ := by
    cases c with
    | point i => exact hpi i
    | ref j =>
      change Op (glPerm ℂ (perm j))⁻¹.val Γ
      rw [← map_inv]
      exact (op_glPerm _).mono hΓ
    | base =>
      change Op (1 : (Matrix B.Leg B.Leg ℂ)ˣ)⁻¹.val Γ
      rw [inv_one]
      exact Op.one.mono hΓ
  refine ⟨zero_le_one.trans hΓ, fun l => ?_, fun l => ?_, fun b => ?_, hw, fun j => ?_⟩
  · exact (hatom _).reindex r r
  · change Op (glReindex r.symm (complexAtom point perm _))⁻¹.val Γ
    rw [← map_inv, glReindex_val]
    exact (hatom' _).reindex r r
  · cases b
    · exact ((op_proj future).reindex r r).mono hΓ
    · change Op ((proj ℂ (present ∪ future)).submatrix r r) Γ
      exact ((op_proj (present ∪ future)).reindex r r).mono hΓ
  · rcases j with l | b
    · exact hl l
    · cases b
      · exact h₁
      · exact h₂

end
end SectionConjecture.LogBound.TraceCharts
