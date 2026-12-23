import SectionConjecture.LogBound.Reverse.Finite
import SectionConjecture.LogBound.Reverse.Complex

/-!
# Two orders for one sample of operands

Lemma 22.2 (`lem:pivot`) and Corollary 23.5 (`cor:orduse`).
The two lists of rows have different price data. The only geometric
input common to the two orders is the list of compiled windows at each
place. It determines the operand identifications in both directions.
-/

namespace SectionConjecture.LogBound.Reverse

noncomputable section

open OAI.NumberTheory.Transcendence Schanuel Schanuel.ShiftedLattice
open Volume Construction
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

open Schanuel.Presentation Schanuel.Pairing Tensor PadicSchanuel.LocalWeights
open Output.Family (weight)
open Flags Hubs UnitGrid
local instance : Presentation.Sound := Presentation.Sound.holds
local instance : HasCellAction := HasCellAction.holds
local instance [HasFullValueGroup] : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {α β : Type} {f g : Term α} {x y : Term β} {n P D : ℕ}
  [NeZero P] [NeZero D]

/-- Switching the two branches permutes the equation rows without
changing the factor that restores volume units. -/
theorem weight_swap (u v : Term α) (r : ℝ) : weight v u r = weight u v r := by
  unfold weight Stack.Window.Rows
  rw [Fintype.card_sum, Fintype.card_sum, Nat.add_comm]

/-- Use the program's own coordinates for the first order. -/
def identity (R : Operands.{1} n) : Present R R where
  scale := rfl
  e _ := OrderIso.refl _
  first _ := rfl
  second _ := rfl
  translates _ _ _ := rfl
  volume _ _ _ := rfl

variable {p h d j : ℕ} [Fact p.Prime] {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}
  {L : Lists p h d U ok} {I : Type} {A : I → Decay} {σ : ℝ}
  {u : ∀ i ν, Torus p (L.dim i ν)} {ν : Request h d} {a : Test}
  {t : Thresholds A σ} {T : Signed.Trials n t}
  [HasFullValueGroup] (π : LocalPriceExtension p)
  (b : Fin n → Local f g P) (c : Fin n → Arch x y D)
  (hn : 0 < n) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
  (same : weight f g P = weight x y D) (weights : ∀ q, T.weight q = weight f g P)

/-- Compile the forward arithmetic rows with unchanged coordinates. -/
def direct (rows : ∀ q : t.mesh.Q, Nonempty
    (ValuedWindow.Rows L j u ν a (T.block q) (fun i => (b i).forward)
      (fun i => (c i).forward) (r * q) (s * q))) :
    Programs T L j u ν a (ValuedWindow.operands (fun i => (b i).forward) hn hr)
      (WindowPrice.operands (fun i => (c i).forward) hn hs) where
  place := π
  α := α
  β := β
  f := f
  g := g
  x := x
  y := y
  m := P
  l := D
  finite := Nat.cast_pos.mpr (NeZero.pos _)
  infinite := Nat.cast_pos.mpr (NeZero.pos _)
  same := same
  weights := weights
  receiver i := (b i).forward
  source i := (c i).forward
  toP := identity _
  toC := identity _
  rows := rows

/-- Compile the reverse arithmetic rows against the same two
lists of operands. The multiplier is specified in forward order
and the transfer is inverted separately at each entry. -/
def inverse (rows : ∀ q : t.mesh.Q, Nonempty
    (ValuedWindow.Rows L j u ν a (T.block q) (fun i => (b i).backward)
      (fun i => (c i).backward) (r * q) (s * q))) :
    Programs T L j u ν a (ValuedWindow.operands (fun i => (b i).forward) hn hr).reverse
      (WindowPrice.operands (fun i => (c i).forward) hn hs).reverse where
  place := π
  α := α
  β := β
  f := g
  g := f
  x := y
  y := x
  m := P
  l := D
  finite := Nat.cast_pos.mpr (NeZero.pos _)
  infinite := Nat.cast_pos.mpr (NeZero.pos _)
  same := (weight_swap f g P).trans (same.trans (weight_swap x y D).symm)
  weights q := (weights q).trans (weight_swap f g P).symm
  receiver i := (b i).backward
  source i := (c i).backward
  toP := Local.represents b hn hr
  toC := Arch.represents c hn hs
  rows := rows

end
end SectionConjecture.LogBound.Reverse
