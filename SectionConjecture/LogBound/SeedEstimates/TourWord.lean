import SectionConjecture.LogBound.SeedEstimates.LiftedStops
import SectionConjecture.LogBound.SeedEstimates.OrderExists
import SectionConjecture.LogBound.SeedEstimates.ReferenceFeet

/-!
# Read all the reference paths in one word

Trmark 163–186. There is one name per internal stop of each column.
The initial and final sites are the cusp. An interior return between
two excursions reads the displacement-one section instead.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

abbrev Vertex (I : Type) (m : ℕ) := Option Bool ⊕ Places I m

variable {I : Type} {m n : ℕ}

abbrev cusp : Vertex I m := .inl none
abbrev origin : Vertex I m := .inl (some false)
abbrev tip : Vertex I m := .inl (some true)

/-- The indices of the matrix are unchanged throughout the traversal. -/
def label (m : ℕ) (i : I) (k : Fin (m + 2 + 1)) : Vertex I m :=
  Stop.read Sum.inr origin tip ((itinerary m i).stop k)

theorem label_eq (i : I) (k : Fin (m + 2 + 1)) :
    label m i k = if k.val = 0 then origin else if h : k.val = m + 2 then tip
      else Sum.inr (i, ⟨k.val - 1, by omega⟩) := by
  cases k using Fin.cases
  · simp [label, origin, Stop.read]
  · rename_i k
    cases k using Fin.lastCases
    · rw [Fin.succ_last, label, (itinerary m i).last]
      simp [Stop.read]
    · rename_i k
      have ne : k.val ≠ m + 1 := by omega
      simp [label, Stop.read, ne]

theorem consecutive (i : I) (k : Fin (m + 2)) :
    label m i k.castSucc ≠ label m i k.succ ∧
      (label m i k.castSucc ∈ Set.range Sum.inr ∨ label m i k.succ ∈ Set.range Sum.inr) := by
  rw [label_eq, label_eq]
  have hc : k.castSucc.val = k.val := rfl
  have hs : k.succ.val = k.val + 1 := rfl
  split_ifs <;> simp [origin, tip, Fin.ext_iff] <;> omega

theorem read_label {R : Type} (w : Vertex I m → R) (i : I) (k) :
    w (label m i k) =
      Stop.read (w ∘ Sum.inr) (w origin) (w tip) ((itinerary m i).stop k) := by
  unfold label
  cases (itinerary m i).stop k <;> rfl

variable (o : ExcursionOrder (fun _ : I => m + 2) n)

def word (k : Fin (n + 1)) : Vertex I m :=
  if k = 0 ∨ k = Fin.last n then cusp
  else ExcursionOrder.read origin (label m) (o.atStep k)

theorem word_start : word o 0 = cusp := ite_eq_left (.inl rfl)

theorem word_end : word o (Fin.last n) = cusp := ite_eq_left (.inr rfl)

theorem word_tip (i : I) : word o (o.pos i).succ = tip := by
  have last : stopIndex (fun _ : I => m + 2) i (Fin.last (m + 2)) =
      some ⟨i, Fin.last (m + 1)⟩ := by
    rw [← Fin.succ_last]
    rfl
  have inside : (o.pos i).succ ≠ Fin.last n := by
    intro h
    have eq := o.tip i
    rw [h, o.finish, last] at eq
    cases eq
  rw [word, ite_eq_right (not_or.mpr ⟨Fin.succ_ne_zero _, inside⟩), o.tip, last]
  change label m i (Fin.last (m + 1)).succ = tip
  rw [Fin.succ_last, label_eq]
  simp

variable {J : Type} {T : J → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} [Fintype I] [DecidableEq I]
    {B : ∀ j, MarkedBlock (P j) I} {y : ∀ j, (P j).Y} (a : ∀ j, PathDesign (B j).gen (y j))

theorem word_middle (j : J) (k : Fin (n + 1)) (nz : k ≠ 0) (last : k ≠ Fin.last n) :
    word o k = Stop.read Sum.inr origin tip
      (instruction (B := B) (Z := fun _ => Places I m)
        (fun j => routes (a j) m) (fun _ => o) j k) := by
  rw [word, ite_eq_right (not_or.mpr ⟨nz, last⟩)]
  unfold instruction
  change _ = Stop.read Sum.inr origin tip (ExcursionOrder.read .start
    (fun i => (itinerary m i).stop) (o.atStep k))
  cases o.atStep k <;> rfl

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
