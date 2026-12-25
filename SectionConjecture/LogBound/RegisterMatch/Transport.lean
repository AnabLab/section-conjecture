import SectionConjecture.LogBound.RegisterMatch.Labels

/-!
# Descent of the two label changes

Section 20 and Lemma 21.5. The change of scalar labels
must preserve the pairing with the normalized wire transition.
Use its restriction on the original registers.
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

variable (M : AddAut (Columns Z.moving.α K)) {J : Type}

omit [Fintype I] [DecidableEq I] in
/-- Projecting to the moving group remembers the unreduced change. -/
theorem changed_moving (u : Register Z K) :
    moving (b.change a c M u) = M (moving u) := rfl

/-- At every position, pair the moving transition with the
change of the scalar label in the full matrix. The whole
character then changes by the contragredient on the original
wire register. -/
theorem transport (u : JointFlags.Labels (Columns Z.moving.α K) J)
    {z w : JointFlags.Labels (b.shape.Wire → Word K) J}
    (hz : ∀ j v, w j (TorusActions.wire b.shape (a.ratio c) (a.offsets c) v) = z j v) :
    b.read (labels M J u) w = labels (b.change a c M) J (b.read u z) := by
  funext j
  refine AddChar.ext _ _ ?_
  intro x
  obtain ⟨t, rfl⟩ := (b.change a c M).surjective x
  rw [applied, changed_moving, scalarWire_change, hz]
  change u j (M.symm (M (moving t))) * z j (b.scalarWire t) =
    b.read u z j ((b.change a c M).symm (b.change a c M t))
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, applied]

end Layout

end
end SectionConjecture.LogBound.RegisterMatch
