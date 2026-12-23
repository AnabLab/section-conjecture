import SectionConjecture.LogBound.DigitBlocks.Even
import SectionConjecture.LogBound.DigitBlocks.Readings
import SectionConjecture.LogBound.Flags.Presentation

/-!
# The raw presentation and the polynomial filtration

Section 16 (`sec:merge`), Lemma 16.1 (`lem:slot`). Given the
presentation before the choice of levels, build the common diagram
and the hyperplane at any requested translation. The long list
projects to the polynomial and equation columns only after the
scalar sublist has been set to zero.
-/

namespace SectionConjecture.LogBound.DigitBlocks

noncomputable section

open Flags Ranks

variable {h d : ℕ}

/-- The data before dividing the polynomial digits into intervals.
Only the ordinary scalar sublist has a specified lift. -/
structure Coefficients (h d : ℕ) where
  bits : ℕ
  A : Type
  C : Type
  X : Type
  O : Type
  I : Type
  [groupA : AddCommGroup A]
  [groupC : AddCommGroup C]
  [groupX : AddCommGroup X]
  [groupO : AddCommGroup O]
  [groupI : AddCommGroup I]
  displayed : AddSubgroup A
  project : displayed →+ Scalar C X O
  lift : Scalar C X O →+ displayed
  section_lift : Function.RightInverse lift project
  coeff : project.ker →+ Block h d bits × I
  onto : Function.Surjective coeff

attribute [instance] Coefficients.groupA Coefficients.groupC Coefficients.groupX
  Coefficients.groupO Coefficients.groupI

namespace Coefficients

variable (p : Coefficients h d)

/-- Forget the equation variables, retaining their full preimage. -/
def poly : p.project.ker →+ Block h d p.bits :=
  (AddMonoidHom.fst _ _).comp p.coeff

/-- Every vector can be lifted even with equations zero. -/
theorem surj : Function.Surjective p.poly := by
  intro x
  obtain ⟨z, hz⟩ := p.onto (x, 0)
  exact ⟨z, congrArg Prod.fst hz⟩

/-- The inverse image of the constant column with the equations zero. -/
def pc : AddSubgroup p.project.ker :=
  (((AddMonoidHom.single (fun _ : Request h d => ZMod (2 ^ p.bits))
    (origin h d)).range).prod (⊥ : AddSubgroup p.I)).comap p.coeff

/-- The same presentation works for every request. Only the
hyperplane changes. -/
def presentation (s : ℕ) (ν : Request h d) : Presentation where
  A := p.A
  C := p.C
  X := p.X
  O := p.O
  displayed := p.displayed
  project := p.project
  lift := p.lift
  section_lift := p.section_lift
  s := s
  level j := (deep _ (Even.cut s p.bits j)).comap p.poly
  start := by rw [Even.start, deep_zero, AddSubgroup.comap_top]
  down := fun i j hij => AddSubgroup.comap_mono (antitone _ (Even.up s p.bits hij))
  ph := ((row ν p.bits).comp p.poly).ker
  last := by
    rw [Even.last, deep_top, AddMonoidHom.comap_bot]
    intro z hz
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.mp hz, map_zero]

/-- Display both the polynomial projection and its constant line. -/
def layout (s : ℕ) (ν : Request h d) : Layout (p.presentation s ν).registers h d where
  bits := p.bits
  poly := p.poly
  onto := p.surj
  pc := p.pc
  cut := Even.cut s p.bits
  start := Even.start s p.bits
  up := Even.up s p.bits
  last := Even.last s p.bits
  level _ := rfl

/-- The common diagram uses the row at zero and the same number
of cuts at all integer labels. -/
def diagram (P : ℕ → Coefficients h d) (s : ℕ) : Diagram h d where
  r k := ((P k).presentation s (origin h d)).registers
  s := s
  count _ := rfl
  layout k := (P k).layout s (origin h d)

/-- The hyperplane at zero is exactly the condition that the constant
term vanishes. No factorial must be a unit in the coefficient ring. -/
theorem row_origin {b : ℕ} (x : Block h d b) :
    row (origin h d) b x = x (origin h d) := by
  classical
  change (∑ i, ((Int.castRingHom (ZMod (2 ^ b))) (evaluation h d (origin h d) i)) *
    x i) = _
  rw [Finset.sum_eq_single (origin h d)]
  · simp [evaluation, origin]
  · intro i _ hi
    have : ∃ j, i.exp j ≠ 0 := by
      by_contra! hf
      exact hi (Request.ext hf)
    obtain ⟨j, hj⟩ := this
    have hz : evaluation h d (origin h d) i = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp only [origin, Nat.cast_eq_zero, Nat.descFactorial_eq_zero_iff_lt]
      exact Nat.pos_of_ne_zero hj
    rw [hz, map_zero, zero_mul]
  · simp

/-- In the relabelled diagram the new hyperplane is defined
by evaluation at ν. The other three flags are fixed by `Layout.fixed`. -/
theorem atRequest_ph (s : ℕ) (ν : Request h d) :
    ((p.layout s (origin h d)).atRequest ν).ph = ((row ν p.bits).comp p.poly).ker :=
  rfl

/-- The projected congruence test is the intermediate subgroup on
this presentation with the exact hyperplane at ν. -/
theorem digit_row (s j : ℕ) (ν : Request h d) :
    (p.layout s ν).display.D j ν = (p.presentation s ν).registers.D j :=
  (p.layout s ν).D j ν rfl

/-- A single translation length suffices for all the levels. -/
theorem width_le {s m : ℕ} (hcap : p.bits ≤ (s + 1) * m)
    (ν : Request h d) (j : ℕ) :
    (p.layout s ν).display.width j ≤ m :=
  Even.upper hcap j

end Coefficients

end
end SectionConjecture.LogBound.DigitBlocks
