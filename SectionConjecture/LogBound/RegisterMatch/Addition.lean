import SectionConjecture.LogBound.RegisterMatch.Read

/-!
# Addition on the encoded register

Section 18 (`sec:code4`) and §20. Characters on the pinned
wire pull back along the same map as the scalar coordinates,
before imposing the diagonal equations.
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

open PolynomialCopies

variable (u v : Register Z K)

/-- Addition on one side of the scalar list. -/
theorem side_add (j : Bool) : side (u + v) j = side u j + side v j := by
  cases j <;> rfl

omit [Fintype I] [DecidableEq I] in
/-- The combined scalar input list is additive. -/
theorem scalars_add : b.scalars (u + v) = b.scalars u + b.scalars v := by
  funext i
  simp only [scalars, Function.comp_apply, Pi.add_apply]
  rcases b.slots i with a | ⟨j, k⟩
  · rfl
  · simp only [Sum.elim_inr, side_add]
    rcases k with _ | (k | k) <;> rfl

omit [Fintype I] [DecidableEq I] in
/-- Addition on the two distinct output slots. -/
theorem outputs_add : b.outputs (u + v) = b.outputs u + b.outputs v := by
  funext o j
  simp only [outputs, side_add]
  rfl

omit [DecidableEq I] in
/-- The polynomial input register can be added before or after
encoding the D blocks. -/
theorem packed_add :
    pack b.anchor (TorusActions.part S b.dup (duplicate (u + v))) =
      pack b.anchor (TorusActions.part S b.dup (duplicate u)) +
      pack b.anchor (TorusActions.part S b.dup (duplicate v)) :=
  map_add (pack b.anchor) (TorusActions.part S b.dup (duplicate u))
    (TorusActions.part S b.dup (duplicate v))

/-- All entries of the larger vector can be added in place. -/
theorem scalarWire_add :
    b.scalarWire (u + v) = b.scalarWire u + b.scalarWire v := by
  funext i
  rcases i with j | (k | t)
  · change pad S (b.outputs (u + v)) j = pad S (b.outputs u) j + pad S (b.outputs v) j
    rw [outputs_add, pad, Pi.add_apply, map_add, map_add]
    rfl
  · exact congrFun (b.scalars_add u v) k
  · exact congrFun (b.packed_add u v) t

/-- Map the full pair of registers into the two ambient frames. -/
def place (K : Region) : Register Z K →+ Columns Z.moving.α K × (b.shape.Wire → Word K) :=
  AddMonoidHom.mk' (fun z => (moving z, b.scalarWire z))
    (fun u v => Prod.ext rfl (b.scalarWire_add u v))

/-- No characters of the original register are lost to a kernel. -/
theorem injective (K : Region) : Function.Injective (b.place K) :=
  fun _ _ he => b.recover (congrArg Prod.fst he) (congrArg Prod.snd he)

end Layout

end
end SectionConjecture.LogBound.RegisterMatch
