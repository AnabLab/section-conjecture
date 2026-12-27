import SectionConjecture.LogBound.TorusLevels.HSlots
import SectionConjecture.LogBound.InternalSheets.AxesSamples

/-!
# The perturbation and fixed coordinates of the issued H rows

Trmean 190–205, 217–250 and 316–323, trchoice 407–425. Use the positions
of Δ in the common bank for the inner angles. The samples of both lists
are then fixed by the outer observation. The common bank may have a
different budget and different moving leaves at each label.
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
  (fit : ∀ a, ((Hs.common (F := F a) (s a) (leaf a)).banks fun _ _ => 1).Fits hk b j M E)
  (dir : Bool) (U W : ℝ) (hq : |q| ≤ M)

/-- The internal list at the raw strike, with the prescribed normalization
and order. Both last actions are identities. -/
def internalRows (a : A) :
    MarkedRows hk b j h ((units hk b j).R * q) (c.ordinary + c.privateDim) :=
  ((fit a).price dir).block.marked U W hq

variable (ref : A) {Z : Type} {g : ℕ} (e : Z ≃ Fin g) (δ : Z → Hs.L)
  (pos : Fin g ↪ Fin c.ordinary) {K : ℝ}
  (hpos : ∀ i, Hs.slot (δ (e.symm i)) = finSumFinEquiv (.inl (pos i)))
  (hK : ∀ i, Hs.S (δ i) = K)

local notation "rows" => Hs.internalRows (F := F) s leaf fit dir U W hq

/-- Use precisely the shared arguments of the common substitution, in the
coordinate order of the perturbation. The powers and phases come from
the roots in the packet. -/
def perturbations (hpos : ∀ i, Hs.slot (δ (e.symm i)) = finSumFinEquiv (.inl (pos i)))
    (hK : ∀ i, Hs.S (δ i) = K) : CommonAxes (rows) g K :=
  CommonAxes.ofPositions ref (fun _ i => δ (e.symm i)) pos
    ⟨fun i => Hs.wind (δ (e.symm i)) * Hs.e (δ (e.symm i)),
      fun i => Hs.shift (δ (e.symm i)) ^ (Hs.e (δ (e.symm i)) : ℕ)⟩
    (fun _ => hpos) (fun _ i => hK (e.symm i)) (fun _ _ => rfl) (fun _ _ => rfl)

local notation "axes" => Hs.perturbations (F := F) s leaf fit dir U W hq ref e δ pos hpos hK

variable (hne : Hs.jc ≠ Hs.js)
  (hd : ∀ i, δ i ∈ (Axes.mk Hs.jc Hs.js hne).free)

include hd in
/-- At any two labels the common list has the same cusp and sample slots,
outside the prescribed perturbations. -/
theorem shared_common (a a' : A) :
    SharedSlot (axes).slots ((rows) a) ((rows) a') Hs.jc Hs.jc ∧
    SharedSlot (axes).slots ((rows) a) ((rows) a') Hs.js Hs.js :=
  ((axes).shared_samples a ⟨Hs.jc, Hs.js, hne⟩ (Function.Embedding.refl Hs.L)
    (fun i => δ (e.symm i)) (fun i => hd (e.symm i)) (fun _ => rfl)
    ((rows) a') Hs.js Hs.jc rfl rfl).2.2

variable {Λ : Type} [Fintype Λ] (Ax : Hs.ArcAxes Λ) {F' : HFrame D h}
  (s' : GrowthBudget Hs.K (Sum.elim Ax.e Hs.e))
  (leaf' : ∀ i, D.I → MovingLeaf n d (Option Λ ⊕ Hs.L) (F'.B i).W.gen.portLayout.port)
  (last : ∀ i, Bool → (Block (F'.B i).W.gen.portLayout (Option Λ ⊕ Hs.L) Hs.K)ˣ)
  (fit' : ((arc (F := F') Ax s' leaf').banks last).Fits hk b j M E)

include hd in
/-- The lead list has the same two slots even with a separate choice
of time and error coordinates. These slots sit in the right summand. -/
theorem shared_arc (a : A) :
    let r := (fit'.price dir).block.marked U W hq
    SharedSlot (axes).slots ((rows) a) r Hs.jc (Sum.inr Hs.jc) ∧
    SharedSlot (axes).slots ((rows) a) r Hs.js (Sum.inr Hs.js) :=
  ((axes).shared_samples a ⟨Hs.jc, Hs.js, hne⟩ (Function.Embedding.refl Hs.L)
    (fun i => δ (e.symm i)) (fun i => hd (e.symm i)) (fun _ => rfl)
    ((fit'.price dir).block.marked U W hq) (Sum.inr Hs.js) (Sum.inr Hs.jc) rfl rfl).2.2

end SectionConjecture.LogBound.OperandSheets.HSlots
