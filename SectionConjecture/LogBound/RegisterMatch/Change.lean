import SectionConjecture.LogBound.RegisterMatch.Others

/-!
# The unreduced scalar and moving change

Lemma 20.2 and Addendum `prop:L202`. Use an arbitrary
change of the entire moving module, independently of the
scalar label positions.
-/

namespace SectionConjecture.LogBound.RegisterMatch

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

namespace Layout

variable (b : Layout Z S I d₀)

variable (a c : TorusActions.Endpoint (2 ^ K.len) y)

variable (M : AddAut (Columns Z.moving.α K))

/-- First move the two unrestricted summands, then all remaining
columns in their own coordinates. -/
def change : AddAut (Register Z K) :=
  let t := FlagChanges.joined M (TorusActions.copies S b.dup a c)
  let g := b.others a c
  ((t.prodCongr g.eqs).prodCongr g.short).prodCongr g.short

omit [Fintype I] [DecidableEq I] in
/-- Both copies of the C, X, N, O list transform identically. -/
theorem changed_side (u : Register Z K) (j : Bool) :
    side (b.change a c M u) j = (b.others a c).short (side u j) := by
  cases j <;> rfl

omit [Fintype I] [DecidableEq I] in
/-- The duplicate D inputs change by the same endpoint actions,
with no condition on the moving component of the vector. -/
theorem changed_D (u : Register Z K) :
    duplicate (b.change a c M u) = TorusActions.copies S b.dup a c (duplicate u) := by
  funext i
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The output transformation is read independently on each side. -/
theorem changed_outputs (u : Register Z K) :
    b.outputs (b.change a c M u) =
      fun o => column (a.ratio c) d₀ (a.offsets c) (b.outputs u o) := by
  funext o
  unfold outputs
  rw [changed_side]
  exact b.read_output a c _

omit [Fintype I] [DecidableEq I] in
/-- The equation, constant, X and N positions are all scaled by the
same power of the ratio of generators. -/
theorem changed_scalars (u : Register Z K) :
    b.scalars (b.change a c M u) = factors S (b.scalars u) (a.ratio c) := by
  funext j
  rw [factors, b.common j]
  simp only [scalars, Function.comp_apply]
  cases b.slots j with
  | inl i =>
    rw [← Units.val_pow_eq_pow_val]
    rfl
  | inr p =>
    simp only [Sum.elim_inr, changed_side, read_row]

/-- The combined change on the manuscript registers realizes the
normalized change on one simultaneous pinned frame. -/
theorem scalarWire_change (u : Register Z K) :
    b.scalarWire (b.change a c M u) =
      TorusActions.wire b.shape (a.ratio c) (a.offsets c) (b.scalarWire u) := by
  rw [scalarWire, changed_scalars, changed_D, changed_outputs]
  exact (PolynomialFrames.columns S b.positive b.anchor b.dup (b.scalars u)
    (duplicate u) (b.outputs u) a c b.degree.le).symm

end Layout

end
end SectionConjecture.LogBound.RegisterMatch
