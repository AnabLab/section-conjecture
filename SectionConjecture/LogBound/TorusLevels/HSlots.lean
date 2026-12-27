import SectionConjecture.LogBound.TorusLevels.HProgram

/-!
# The uniform frame and the shared slots of the H program

Doubt 4b in #3672, step 2 (P2b); part of #2101 and #2130, on the way to `gate_lists` (#2098,
F9/G9 at H).

trmean 190–205, trchoice 407–425. The H program (`OperandSheets.HProgram`) is built from data
fixed before the draw and common to all labels:

* `HFrame.uniform`: one ambient scored bank for the whole H key, with the preparations and the
  present and future ports indexed by the window of a position. So `X` and `B` of the frame are
  constant by definition.
* `HSlots`: the shared axes `L`, with their root orders, depths, slots, winds and shifts, the
  sampling and cusp variables `js`, `jc`, and one coefficient field with its embedding and the
  primitive root `ζ`.
* `ArcAxes`: the time and error axes `Option Λ` of the arc calculation, with their own root
  orders, depths, winds, shifts and slots, disjoint from the shared slots.
* `HSlots.arc`, `HSlots.common`: the arc expansion on `Option Λ ⊕ L` and the common expansion on
  `L`, given the budget and the moving leaves of each. The shared axes enter the arc expansion by
  `Sum.inr`, so the root orders, depths, slots, winds, shifts, `js`, `jc` and `ζ` of the two
  expansions agree on them by definition.

Still to be supplied: the moving leaves of the two expansions from the arc data indexed by the arc
lifts and the common data indexed by the common lifts, at the issued centres `qa x`, `qb y`; their
numbers (`HProgram.LeadNumbers` of #3787 for the arc, depth, pit and motion for the common).
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Pairing
open MarkedSystems HodgeBounds MarkedCharts MovingGates FourierGates TateSeeds SignedSamples
open OperandLetters Schanuel.ThermalPrice PlacementMean InternalSheets PriceRows CostedLists
open MarkedCatalogue
open scoped Classical

namespace OperandSheets

variable {D : Design} {h : ℕ}

/-- **The uniform frame**: one ambient scored bank `B` on the ports `X` for every position, with
the preparations and the present and future ports of a position read at its window `win i`. -/
def HFrame.uniform {X : Type} [Fintype X] (B : Scored.Bank X) {W : Type} (win : Fin h → W)
    (prep : W → D.I ⊕ D.J → Slot D.q × List Bool → Equiv.Perm B.W.gen.portLayout.port)
    (present future : W → Set B.Leg) (disjoint : ∀ w, Disjoint (present w) (future w)) :
    HFrame D h where
  X _ := X
  B _ := B
  prep i := prep (win i)
  present i := present (win i)
  future i := future (win i)
  disjoint i := disjoint (win i)

/-- **The shared slots of the H program**, common to all labels and both expansions and fixed
before the draw: the shared axes with their root orders, depths, slots, winds and shifts, the
sampling and cusp variables, and one coefficient field with its embedding and primitive root. -/
structure HSlots (o d : ℕ) where
  /-- The shared axes. -/
  L : Type
  [finite : Fintype L]
  /-- The coefficient field. -/
  K : Type
  [field : Field K]
  [number : NumberField K]
  /-- The root orders. -/
  e : L → ℕ+
  /-- The embedding of the coefficients. -/
  ι : K →+* qbar
  /-- The depths. -/
  S : L → ℝ
  /-- The slots. -/
  slot : L ↪ Fin o
  /-- The winds. -/
  wind : L → ℕ+
  /-- The shifts. -/
  shift : L → Circle
  /-- The sampling variable. -/
  js : L
  /-- The cusp variable. -/
  jc : L
  /-- The primitive root of the Fourier conjugation. -/
  ζ : K
  hζ : IsPrimitiveRoot ζ d

namespace HSlots

attribute [instance] HSlots.finite HSlots.field HSlots.number

variable {o d : ℕ} (Hs : HSlots o d)

/-- **The time and error axes of the arc calculation** (`none` is the time): their root orders,
depths, winds, shifts and slots, disjoint from the shared slots. -/
structure ArcAxes (Λ : Type) where
  /-- The root orders. -/
  e : Option Λ → ℕ+
  /-- The depths. -/
  S : Option Λ → ℝ
  /-- The slots of the time and error axes. -/
  slot : Option Λ → Fin o
  /-- The winds. -/
  wind : Option Λ → ℕ+
  /-- The shifts. -/
  shift : Option Λ → Circle
  inj : Function.Injective (Sum.elim slot Hs.slot)

variable {Λ : Type} [Fintype Λ] {Hs} (Ax : Hs.ArcAxes Λ) {F : HFrame D h} {n : ℕ}

/-- **The arc expansion** on the time and error axes and the shared axes, with its budget and
moving leaves. -/
def arc (s : GrowthBudget Hs.K (Sum.elim Ax.e Hs.e))
    (leaf : ∀ i, D.I → MovingLeaf n d (Option Λ ⊕ Hs.L) (F.B i).W.gen.portLayout.port) :
    HExpansion F o n d where
  L := Option Λ ⊕ Hs.L
  K := Hs.K
  e := Sum.elim Ax.e Hs.e
  ι := Hs.ι
  S := Sum.elim Ax.S Hs.S
  s := s
  slot := ⟨Sum.elim Ax.slot Hs.slot, Ax.inj⟩
  wind := Sum.elim Ax.wind Hs.wind
  shift := Sum.elim Ax.shift Hs.shift
  js := .inr Hs.js
  jc := .inr Hs.jc
  ζ := Hs.ζ
  hζ := Hs.hζ
  leaf := leaf

variable (Hs)

/-- **The common expansion** on the shared axes, with its budget and moving leaves. -/
def common (s : GrowthBudget Hs.K Hs.e)
    (leaf : ∀ i, D.I → MovingLeaf n d Hs.L (F.B i).W.gen.portLayout.port) : HExpansion F o n d where
  L := Hs.L
  K := Hs.K
  e := Hs.e
  ι := Hs.ι
  S := Hs.S
  s := s
  slot := Hs.slot
  wind := Hs.wind
  shift := Hs.shift
  js := Hs.js
  jc := Hs.jc
  ζ := Hs.ζ
  hζ := Hs.hζ
  leaf := leaf

variable {Hs}

omit [Fintype Λ] in
/-- The shared slots are outside the slots of the time and error axes. -/
theorem slot_ne (a : Option Λ) (l : Hs.L) : Ax.slot a ≠ Hs.slot l := fun h =>
  Sum.inl_ne_inr (Ax.inj (a₁ := .inl a) (a₂ := .inr l) h)

end HSlots

end OperandSheets

end SectionConjecture.LogBound
