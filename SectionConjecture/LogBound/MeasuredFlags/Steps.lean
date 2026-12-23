import SectionConjecture.LogBound.DigitBlocks.Readings
import SectionConjecture.LogBound.Flags.Slots

/-!
# The positive levels of the five reference flags

Sections 16 and 17. Keep the repeated top and any zero levels.
There is one flag for each of H, F, E and the graph, and one
flag V for each request on the same common registers.
-/

namespace SectionConjecture.LogBound.MeasuredFlags

open Flags Ranks DigitBlocks

noncomputable section

variable {r : ℕ → Registers} {h d : ℕ}

/-- The actual restriction at each positive level. Position j here
corresponds to j+1 in the ordinary flag. -/
structure Steps (r : ℕ → Registers) where
  n : ℕ
  pos : 0 < n
  Y : ℕ → Restrictions (fun k => (r k).AB)
  down : Antitone Y
  stop : Y n = ⊥

namespace Steps

/-- A reference with just one positive level. -/
def one (S : Restrictions (fun k => (r k).AB)) : Steps r where
  n := 1
  pos := Nat.one_pos
  Y j k := single (S k) (j+1)
  down := by
    apply antitone_nat_of_succ_le
    intro j k
    exact bot_le
  stop := rfl

/-- The single arc test. -/
def H (a : ℕ → Registers) : Steps a := one fun k => (a k).H

/-- Copy of the whole first register at the common centre. -/
def E (r : ℕ → Registers) : Steps r := one fun k => (r k).E

/-- Graph of the common scalar inclusion. -/
def graph (r : ℕ → Registers) : Steps r := one fun k => (r k).graph

/-- The fixed flag F. -/
def F (p : Diagram h d) : Steps p.r where
  n := p.s + 2
  pos := by omega
  Y j k := (p.r k).F (j+1)
  down := fun _ _ e k => (p.r k).flag_F.down (Nat.succ_le_succ e)
  stop := by
    funext k
    rw [← p.count k]
    exact (p.r k).flag_F.stop

/-- Antitonicity and support of V follow by three applications of
Lemma 15.1 and the exact slot identity of Lemma 16.1. -/
theorem flag_V (a : Registers) : Flag a.V (a.s + 5) := by
  have f := ((a.flag_F.push a.H).push a.E).push a.graph
  rw [a.slot] at f
  exact ⟨f.start, f.down, by simp [Registers.V]⟩

/-- The varying flag. Replacing the defining hyperplane preserves
both the scalar inclusion and the level count. -/
def V (p : Diagram h d) (ν : Request h d) : Steps p.r where
  n := p.s + 4
  pos := by omega
  Y j k := ((p.layout k).atRequest ν).V (j+1)
  down := fun _ _ e k => (flag_V ((p.layout k).atRequest ν)).down (Nat.succ_le_succ e)
  stop := by
    funext k
    rw [← p.count k]
    exact (flag_V ((p.layout k).atRequest ν)).stop

end Steps

end
end SectionConjecture.LogBound.MeasuredFlags
