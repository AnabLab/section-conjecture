import SectionConjecture.LogBound.TorusLevels.HSlotSamples
import SectionConjecture.LogBound.MarkedCatalogue.DirectedBlocks

/-!
# Common axes for the two compiled H lists

Trchoice 407–425 and trmean 217–250. The common row determines the
perturbation angles after rounding. At each label, the arc row and
the common row retain the two distinguished samples from the reference.
The same fit bounds the reference bank and both aligned terms.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.OperandSheets.HSlots

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean OperandLetters SignedSamples InternalSheets PriceRows CostedLists MarkedCatalogue
open RowLaws TraceRows MovingGates
open scoped Classical

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {c : RowLaws.Parameters} {D : Design} {h n d : ℕ} [NeZero n] [NeZero d]
  {k M q : ℝ} {hk : 2 ≤ k} {b j : ℕ} {E : Envelope}
  (Hs : HSlots (c.ordinary + c.privateDim) d)
  {A : Type} {F : A → HFrame D h}
  (s : A → GrowthBudget Hs.K Hs.e)
  (leaf : ∀ a i, D.I → MovingLeaf n d Hs.L ((F a).B i).W.gen.portLayout.port)
  (p : ℕ) [Fact p.Prime] {ε : ℝ} (hε : 0 < ε)
  (fit : ∀ a, ((Hs.common (F := F a) (s a) (leaf a)).banks fun _ _ => 1).Fits hk b j (M + ε / (units hk b j).R) E)
  (dir : Bool) (U W : ℝ) (hq : |q| ≤ M)

/-- The issued common row with the raw strike and both aligned operands. -/
def gridRows (a : A) :
    MarkedRows hk b j h ((units hk b j).R * q) (c.ordinary + c.privateDim) :=
  (GateBlock.AtPrice.compile p hε ((fit a).price false) dir).gates.marked U W hq

variable (ref : A) {Z : Type} {g : ℕ} (e : Z ≃ Fin g) (δ : Z → Hs.L)
  (pos : Fin g ↪ Fin c.ordinary) {K : ℝ}
  (hpos : ∀ i, Hs.slot (δ (e.symm i)) = finSumFinEquiv (.inl (pos i)))
  (hK : ∀ i, Hs.S (δ i) = K)

local notation "rows" => Hs.gridRows (F := F) s leaf p hε fit dir U W hq

/-- Use precisely the shared arguments of the common substitution, in the
coordinate order of the perturbation. The powers and phases come from
the roots in the packet. -/
def gridAxes (hpos : ∀ i, Hs.slot (δ (e.symm i)) = finSumFinEquiv (.inl (pos i)))
    (hK : ∀ i, Hs.S (δ i) = K) : CommonAxes (rows) g K :=
  CommonAxes.ofPositions ref (fun _ i => δ (e.symm i)) pos
    ⟨fun i => Hs.wind (δ (e.symm i)) * Hs.e (δ (e.symm i)),
      fun i => Hs.shift (δ (e.symm i)) ^ (Hs.e (δ (e.symm i)) : ℕ)⟩
    (fun _ => hpos) (fun _ i => hK (e.symm i)) (fun _ _ => rfl) (fun _ _ => rfl)

local notation "axes" => Hs.gridAxes (F := F) s leaf p hε fit dir U W hq ref e δ pos hpos hK

variable (hne : Hs.jc ≠ Hs.js)
  (hd : ∀ i, δ i ∈ (Axes.mk Hs.jc Hs.js hne).free)

variable {Λ : Type} [Fintype Λ] (Ax : Hs.ArcAxes Λ) {F' : HFrame D h}
  (s' : GrowthBudget Hs.K (Sum.elim Ax.e Hs.e))
  (leaf' : ∀ i, D.I → MovingLeaf n d (Option Λ ⊕ Hs.L) (F'.B i).W.gen.portLayout.port)
  (last : ∀ i, Bool → (Block (F'.B i).W.gen.portLayout (Option Λ ⊕ Hs.L) Hs.K)ˣ)
  (fit' : ((arc (F := F') Ax s' leaf').banks last).Fits hk b j (M + ε / (units hk b j).R) E)

include hd in
/-- Use a single reference label for the two lists, allowing different
coefficient budgets and different marked leaves at the observed label. -/
theorem shared_grid (a a' : A) :
    let r := (GateBlock.AtPrice.compile p hε (fit'.price false) dir).gates.marked U W hq
    SharedSlot (axes).slots ((rows) a) r Hs.jc (Sum.inr Hs.jc) ∧
    SharedSlot (axes).slots ((rows) a) r Hs.js (Sum.inr Hs.js) ∧
    SharedSlot (axes).slots ((rows) a) ((rows) a') Hs.jc Hs.jc ∧
    SharedSlot (axes).slots ((rows) a) ((rows) a') Hs.js Hs.js := by
  intro r
  have both := (axes).shared_samples a ⟨Hs.jc, Hs.js, hne⟩ (Function.Embedding.refl Hs.L)
    (fun i => δ (e.symm i)) (fun i => hd (e.symm i)) (fun _ => rfl)
  have arc := (both r (Sum.inr Hs.js) (Sum.inr Hs.jc) rfl rfl).2.2
  exact ⟨arc.1, arc.2, (both ((rows) a') Hs.js Hs.jc rfl rfl).2.2⟩

end SectionConjecture.LogBound.OperandSheets.HSlots

namespace SectionConjecture.LogBound.OperandSheets.HExpansion

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ThermalPrice
open PlacementMean OperandLetters SignedSamples InternalSheets PriceRows CostedLists MarkedCatalogue
open scoped Classical

variable {D : Design} {h o n d : ℕ} [NeZero n] [NeZero d]
    {X W : Type} [Fintype X] {B : Scored.Bank X} {win : Fin h → W}
    {prep : W → D.I ⊕ D.J → Slot D.q × List Bool → Equiv.Perm B.Leg}
    {present future : W → Set B.Leg} {disj : ∀ w, Disjoint (present w) (future w)}
    {x : HExpansion (HFrame.uniform (D := D) B win prep present future disj) o n d}
    {last : Fin h → Bool → (Block B.W.gen.portLayout x.L x.K)ˣ}
    {κ M δ : ℝ} {hk : 2 ≤ κ} {b j : ℕ} {E : Envelope}

/-- The numerical inputs outside the sheet bound in the physical comparison,
with the two terms in precisely the order of the issued grid. -/
theorem grid_size (p : ℕ) [Fact p.Prime] (hδ : 0 < δ)
    (fit : (x.banks last).Fits hk b j (M + δ / (units hk b j).R) E) (dir : Bool) :
    let R := signal κ j
    let gate := (GateBlock.AtPrice.compile p hδ (fit.price false) dir).gates
    gate.N ≤ E.F ∧ B.Heated (units hk b j) E.F ∧
    (∃ D₁ : ℝ, BankSize κ b j D₁ X ∧ 8 * D₁ + 2 ≤ E.F) ∧
    (alignTerm p δ (D.pair.term R (!dir))).size + (alignTerm p δ (D.pair.term R dir)).size =
      D.pair.letters ∧ (D.pair.letters : ℝ) + 2 ≤ E.F := by
  intro R gate
  let i : Fin h := ⟨0, fit.pos⟩
  refine ⟨(GateBlock.AtPrice.compile p hδ (fit.price false) dir).size, fit.heat i,
    ⟨_, fit.size.choose_spec.2 i, fit.size.choose_spec.1⟩, ?_, fit.letters⟩
  rw [alignTerm_size, alignTerm_size]
  have sz := (D.pair.row_format.choose_spec R (signal_pos (one_lt_two.trans_le hk) j) (!dir)).1
  rw [Bool.not_not] at sz
  exact sz

end SectionConjecture.LogBound.OperandSheets.HExpansion
