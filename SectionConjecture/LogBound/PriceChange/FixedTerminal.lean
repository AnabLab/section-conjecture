import SectionConjecture.LogBound.PriceChange.FixedLast
import SectionConjecture.LogBound.TorusLevels.WindowBank

/-!
# The terminal budget on the preassigned arithmetic H panel

Trmean 22–31 and 190–222. Fix the port numbering before choosing the
thermal realization. The terminal action is the one identified with
`panelLast` by `Columns.Charts.fixed_last`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.FixedPorts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit Window FullRows OperandLetters OperandSheets PlacementMean
open scoped Classical

variable {δ : Type} (X Z Y : Reg δ) (P : ℕ) [NeZero P] (m : δ → ℕ) [∀ i, NeZero (m i)]
    (D : Design)
    (A : ∀ l, Fin (D.g l) → Reg δ) (cf : ∀ l j i, GHZ.Config (A l j i))
    (π : ∀ l i, (X.prod (Z.prod Y)) i ≃ ∀ j, A l j i)
    (i : δ) (t ε : ℝ)

local notation "pages" => X.prod (Z.prod Y)
local notation "bank₀" => bank (pages) P m t ε D.q i
local notation "leg₀" => leg (pages) P m t ε D.q i

/-- The same arithmetic bank for every occurrence and label of a key. -/
def issuedBank : HSlots.WindowBank D P where
  X := row (pages) P m D.q i
  bank := bank₀
  prep _ l a := prep (pages) P m D A cf π i (leg₀) (letter (l, some a))
  present pp := (leg₀).symm ⁻¹' presentSet pp m ((pages).prod (pad (pages) D.q)) i
  future pp := (leg₀).symm ⁻¹' futureSet pp m ((pages).prod (pad (pages) D.q)) i
  disjoint _ := Set.disjoint_left.mpr (fun _ hp hf => hf.2 hp)

local notation "wb₀" => issuedBank X Z Y P m D A cf π i t ε

variable {J L : Type} [Fintype J] [Field L] [NumberField L]

/-- Reassemble the fixed row that occurs on the right of `Charts.fixed_window`. -/
theorem issuedBank_window (pp : Fin P) (g : D.I → (Block (bank₀).W.gen.portLayout J L)ˣ)
    (H : Bool → (Block (bank₀).W.gen.portLayout J L)ˣ) :
    window (pages) P m D A cf π i pp t ε g H =
      ⟨⟨g, (wb₀).prep pp⟩, H, (wb₀).present pp, (wb₀).future pp,
        (wb₀).disjoint pp⟩ := rfl

/-- The original terminal allowance survives all identity factors
and the preassigned port numbering. -/
theorem last_carries (n : ℕ) (u : Air J L (Z i × Y i)) (a : Padded (pages) i n)
    {e : J → ℕ+} {s : GrowthBudget L e} (hu : s.Carries u) (b : Bool) :
    s.Carries (last X Z Y i n u a b) := by
  cases b
  · have hm : (0 : GrowthBudget L e).Carries (1 : Air J L (X i)) :=
      GrowthBudget.carries_one _
    have hc : (0 : GrowthBudget L e).Carries (1 : Air J L (a.1 i)) :=
      GrowthBudget.carries_one _
    have hf : (0 : GrowthBudget L e).Carries (1 : Air J L (Fin n)) :=
      GrowthBudget.carries_one _
    have h := (hf.kron ((hm.kron hu).kron hc)).reindex a.2.2
    simp only [GrowthBudget.merge_zero, GrowthBudget.zero_merge] at h
    exact h
  · exact s.carries_one

variable {h : ℕ} (u : Fin h → Air J L (Z i × Y i))

/-- This is exactly the right-hand unit in `Columns.Charts.fixed_last`. -/
def issuedLast (x : Fin h) : Bool → (Block (wb₀).bank.W.gen.portLayout J L)ˣ :=
  last X Z Y i (P * m i) (u x)
    ⟨pad (pages) D.q, (bank₀).W.gen.portLayout, leg₀⟩

theorem issuedLast_carries {e : J → ℕ+} {s : GrowthBudget L e}
    (hu : ∀ x, s.Carries (u x)) :
    ∀ x b, s.Carries (issuedLast X Z Y P m D A cf π i t ε u x b) :=
  fun x => last_carries X Z Y i (P * m i) (u x)
    ⟨pad (pages) D.q, (bank₀).W.gen.portLayout, leg₀⟩ (hu x)

end
end SectionConjecture.LogBound.PriceChange.FixedPorts
