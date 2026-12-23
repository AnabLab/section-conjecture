import SectionConjecture.LogBound.ValuedOutput.Relation
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.PresentationLattice

/-!
# The two literal arrows at the finite place

Lemma 22.2 (`lem:pivot`). The same synchronized transfers work
in both directions, with the valued column cost of [S].
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedOutput

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open scoped Classical

open Pivot Stack Stack.Window Schanuel.Pairing

variable [HasFullValueGroup]

variable {α X : Type} [Fintype X] [DecidableEq X]
  {B : Bank X} {t : ℝ} {A C : Branch α}

variable {T : Window B t A C} {L : Bool → (Matrix X X ℂ)ˣ} {Z : Matrix X X ℂ}

open Filter

/-- A literal map of [S] with the cost of moving J synchronized ports.
The output register may vary independently of J. -/
def Maps (J : Type) [Fintype J] {Y : Type} [Fintype Y] [DecidableEq Y]
    (t : ℝ) (p q : PP Y) : Prop :=
  ∃ R, ValuedColumnCost t p.portLayout q.portLayout R
    ((2 * max p.portLayout.rad q.portLayout.rad + t) * bits J) ∧ p.Action q 1 R

/-- Transfer in either direction at the cost of the finite list of columns.
Both independent fill coordinates are transferred as well. -/
theorem Realizes.maps {p q : PP (Bool × X)} (F : Realizes T L Z p)
    (G : Realizes T L Z q) (ht : 0 < t) : Maps (Cols A C) t p q := by
  refine ⟨_, F.slots.transfer_costₚ G.slots ht, ?_⟩
  intro v z h
  rw [one_mulVec, G.sol]
  simp only [Slots.transfer_read]
  exact (F.sol v z).mp h

variable {ι J : Type} [Fintype J] {W : ValuedEnvironment ι} {d : Bulk ι} {Y : Presentation.Frame ι}
  {p q : ValuedPresentation W d Y}

/-- Fixed column count makes the two-directional cost mild for any
representatives satisfying the radius bounds of [S]. -/
theorem literal (h : ∀ᶠ i in W.U, Maps J (W.t i) (p.pp i) (q.pp i)) : p.Lit q 1 := by
  refine ⟨fun i => (2 * max (p.pp i).portLayout.rad (q.pp i).portLayout.rad + W.t i) *
    bits J, ?_, h⟩
  have base := ((p.rad.max q.rad).const_mul (show (0 : ℝ) ≤ 2 by norm_num)).add W.mild_t
  simp only [mul_div_right_comm _ (bits J), add_div, mul_div_assoc,
    ← max_div_div_right (W.eps_pos _).le]
  exact base.mul (W.mild_const _) (fun _ => bits_nonneg _)

/-- The compact and independent realizations are equal in the cloud
when the fixed list of columns works in both directions. -/
theorem equal [ValuedLatticeLaws]
    (h : ∀ᶠ i in W.U, Maps J (W.t i) (p.pp i) (q.pp i) ∧
      Maps J (W.t i) (q.pp i) (p.pp i)) : p.lat = q.lat :=
  le_antisymm (literal (h.mono fun _ hi => hi.1)).lat_le
    (literal (h.mono fun _ hi => hi.2)).lat_le

end
end SectionConjecture.LogBound.ValuedOutput
