import SectionConjecture.LogBound.Coding.OutputTape
import SectionConjecture.LogBound.MarkedWindows.Tape

/-!
# The physical tapes for the marked receiver

Trrank 66–83, trwindow 314–358 and pocode 85–117, 222–230.
Use just the physical coordinate list on both sides, including
the constant basis slot and the independent factorial slot.
The auxiliary letters of the larger encoder are specialized to one
before passing to the layout. The first change acts on N alone.
The second retains it and adds the equation terms on side A.
-/

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding Polylogarithm
open RegisterMatch FinalReturns MvPolynomial Coding.OutputJets
open scoped Classical

/-- The three lists before imposing the two-sided layout. Each
shared or N input has a single code for both copies. -/
structure PhysicalTape (V : FI) (z : Parameters) (I : Type) where
  coord : output V ≃ z.q.α
  selected : ∀ j, z.sel j ≠ coord (.inr 4)
  shared : SharedColumn z I → IntegerEncodingPolynomial (arity V)
  first : z.inputs.α → IntegerEncodingPolynomial (arity V)
  second : z.equations.α → IntegerEncodingPolynomial (arity V)
  fixed : ∀ j, ∀ m ∈ (shared j).support, m .w = 0
  addFirst : ∀ j, ∀ m ∈ (first j).support, 0 < m .w
  addSecond : ∀ j, ∀ m ∈ (second j).support, 0 < m .w

namespace PhysicalTape

variable {V : FI} {z : Parameters} {I : Type} (T : PhysicalTape V z I)

/-- The two shutters in the finite construction leave just this
one variable in the actual layout. -/
def i : z.model.Q := T.coord (.inr 4)

/-- Reindex the collected tape with the physical layout. -/
def weight (u : IntegerEncodingPolynomial (arity V)) : MonomialWeights z.model.Q :=
  rename T.coord (Coding.OutputJets.tape V u)

/-- Every exponent has the prescribed shutter degree, including
after collecting equal terms. -/
theorem origin {u : IntegerEncodingPolynomial (arity V)} {m : z.model.Q →₀ ℕ}
    (hm : m ∈ (T.weight u).support) :
    ∃ a ∈ u.support, m = (restrict V a).mapDomain T.coord ∧ m T.i = a .w := by
  obtain ⟨n, hn, h⟩ := coeff_rename_ne_zero T.coord _ m (mem_support_iff.mp hm)
  obtain ⟨a, ha, rfl⟩ := tape_support u (mem_support_iff.mpr h)
  refine ⟨a, ha, hn.symm, ?_⟩
  rw [← hn, i, Finsupp.mapDomain_apply_of_injective T.coord.injective]
  rfl

/-- No motion of the shutter acts on a shared column. -/
theorem independent (j : SharedColumn z I) : Independent T.i (T.weight (T.shared j)) := by
  intro m hm
  by_contra h
  obtain ⟨a, ha, _, e⟩ := T.origin (u := T.shared j) (mem_support_iff.mpr h)
  exact hm (e.trans (T.fixed j a ha))

/-- Select the shared entries of the scalar table. The N entries
start at zero on each copy. -/
def address (o : z.model.O) : z.model.S → Option (SharedColumn z I)
  | .inl j => if o then none else some (.inl j)
  | .inr (b, row) => if b = o then
      match row with
      | .inl _ => some (.inr (.inr none))
      | .inr (.inl j) => some (.inr (.inr (some j)))
      | .inr (.inr _) => none
    else none

/-- Shared scalar wires in the receiver. -/
def q (o : z.model.O) (j : z.model.S) : MonomialWeights z.model.Q :=
  (address (I := I) (z := z) o j).elim 0 (fun a => T.weight (T.shared a))

/-- The duplicated polynomial block enters only on A. -/
def w (o : z.model.O) (j : I) : MonomialWeights z.model.Q :=
  if o then 0 else T.weight (T.shared (.inr (.inl j)))

/-- The first moving contribution, on both copies of N. -/
def r (j : z.inputs.α) : MonomialWeights z.model.Q := T.weight (T.first j)

/-- The second moving contribution, on equations on A alone. -/
def added (o : z.model.O) : z.model.S → MonomialWeights z.model.Q
  | .inl j => if o then 0 else T.weight (T.second j)
  | .inr _ => 0

/-- The original scalar entries are independent of the shutter. -/
theorem hq (o : z.model.O) (j : z.model.S) : Independent T.i (T.q o j) := by
  unfold q
  cases address (I := I) (z := z) o j with
  | none =>
    intro m _
    simp
  | some a => exact T.independent a

/-- The polynomial entries are independent of the shutter. -/
theorem hw (o : z.model.O) (j : I) : Independent T.i (T.w o j) := by
  unfold w
  split
  · intro m _
    simp
  · exact T.independent _

/-- The selected logarithms omit the shutter. -/
theorem hi (j : z.model.Y) : z.model.sel j ≠ T.i := T.selected j

/-- Every surviving N monomial has positive shutter degree. -/
theorem active_first (j : z.inputs.α) {m} (hm : m ∈ (T.r j).support) : 0 < m T.i := by
  obtain ⟨a, ha, _, e⟩ := T.origin (u := T.first j) hm
  rw [e]
  exact T.addFirst j a ha

/-- Every surviving equation change has positive shutter degree. -/
theorem active_second (o : z.model.O) (j : z.model.S) {m}
    (hm : m ∈ (T.added o j).support) : 0 < m T.i := by
  cases j with
  | inl j =>
    cases o
    · obtain ⟨a, ha, _, e⟩ := T.origin (u := T.second j) hm
      rw [e]
      exact T.addSecond j a ha
    · simp [added] at hm
  | inr => simp [added] at hm

variable [Fintype I] [DecidableEq I]

/-- First shutter motion, adding only the N terms. -/
def firstTape : (z.layout I).shape.Code := FinalReturns.tape (z.layout I) T.q T.w T.r

/-- Second motion, keeping the N contribution and adding equations. -/
def secondTape : (z.layout I).shape.Code :=
  FinalReturns.tape (z.layout I) (T.q + T.added) T.w T.r

end PhysicalTape
end
end SectionConjecture.LogBound.MarkedWindows

namespace SectionConjecture.LogBound.MarkedWindows.PhysicalTape

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding Polylogarithm
open RegisterMatch FinalReturns MvPolynomial
open scoped Classical

variable {V : FI} {z : Parameters} {I : Type} [Fintype I] [DecidableEq I]
  (T : PhysicalTape V z I)

/-- The original scalar table with the second operation inserted only at
the second step. -/
def base (s : Bool) := if s then T.q + T.added else T.q

/-- At either step, the N operation is present on both copies. -/
def step (s : Bool) : (z.layout I).shape.Code :=
  FinalReturns.tape (z.layout I) (T.base s) T.w T.r

/-- The first step uses the original scalar table. -/
theorem step_first : T.step false = T.firstTape := rfl

/-- The second step keeps the N changes and adds the equation changes. -/
theorem step_second : T.step true = T.secondTape := rfl

/-- The defining equation stays on side A and is changed at the second step. -/
theorem equation (s : Bool) (j : z.equations.α) :
    T.step s false (.inl (.inl j)) = T.weight (T.shared (.inl j)) +
      if s then T.weight (T.second j) else 0 := by
  change T.base s false (.inl j) + 0 = _
  cases s <;> simp [base, q, address, added]

/-- The same three families on each side, retained through both steps. -/
theorem row (s o b : Bool) (u : Row (z.systems I)) :
    T.step s o (.inl (.inr (b, u))) =
      if b = o then
        Sum.elim (fun _ => T.weight (T.shared (.inr (.inr none))))
          (Sum.elim (fun j => T.weight (T.shared (.inr (.inr (some j))))) T.r) u
      else 0 := by
  change T.base s o (.inr (b, u)) + correction (z.layout I) T.r o (.inr (b, u)) = _
  rcases u with _ | j | j <;> cases s <;> by_cases h : b = o <;>
    simp [base, added, q, address, correction, Parameters.layout, h]

/-- No change of the duplicated polynomial inputs on either motion. -/
theorem polynomial (s o : Bool) (j : I) :
    T.step s o (.inr (PolynomialCopies.axis z.model.d j)) = T.w o j :=
  PolynomialCopies.polynomial z.model (z.layout I).positive (z.layout I).anchor
    (T.base s + correction (z.layout I) T.r) T.w o j

private theorem from_scalar (s : Bool) (o : Bool) (j : z.model.S)
    {a : z.model.Q →₀ ℕ} (ha : a T.i ≠ 0) (h : a ∈ (T.step s o (.inl j)).support) :
    (∃ l, a ∈ (T.r l).support) ∨ s = true ∧ ∃ l, a ∈ (T.weight (T.second l)).support := by
  rcases j with l | ⟨b, u⟩
  · cases o
    · rw [equation, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h
      have he := T.independent (.inl l) a ha
      change AddMonoidAlgebra.coeff (T.weight (T.shared (.inl l))) a = 0 at he
      rw [he, zero_add] at h
      cases s
      · simp at h
      · exact .inr ⟨rfl, l, mem_support_iff.mpr h⟩
    · change a ∈ (T.base s true (.inl l) + 0).support at h
      cases s <;> simp [base, q, address, added] at h
  · rw [row] at h
    split at h
    · rcases u with _ | l | l
      · exact ((mem_support_iff.mp h) (T.independent (.inr (.inr none)) a ha)).elim
      · exact ((mem_support_iff.mp h) (T.independent (.inr (.inr (some l))) a ha)).elim
      · exact .inl ⟨l, h⟩
    · simp at h

/-- Exact active sets of the two steps. The first contains only the
new N monomials. The second contains their union with the equation changes. -/
theorem moving (s : Bool) (a : z.model.Q →₀ ℕ) :
    a ∈ (z.layout I).shape.active (T.step s) T.i ↔
      (∃ l, a ∈ (T.r l).support) ∨ s = true ∧ ∃ l, a ∈ (T.weight (T.second l)).support := by
  rw [Shape.mem_active]
  constructor
  · rintro ⟨h, ha⟩
    rcases (PolynomialCopies.support z.model (z.layout I).positive (z.layout I).anchor
      (T.base s + correction (z.layout I) T.r) T.w a).mp h with ⟨o, j, hj⟩ | ⟨o, j, hj⟩
    · exact T.from_scalar s o j ha hj
    · exact ((mem_support_iff.mp hj) (T.hw o j a ha)).elim
  · rintro (⟨l, h⟩ | ⟨rfl, l, h⟩)
    · refine ⟨(z.layout I).shape.mem_support.mpr ⟨false, .inl (.inr (false, .inr (.inr l))), ?_⟩,
        (T.active_first l h).ne'⟩
      rw [row]
      exact h
    · have ha := (T.active_second false (.inl l) h).ne'
      refine ⟨(z.layout I).shape.mem_support.mpr ⟨false, .inl (.inl l), ?_⟩, ha⟩
      rw [equation, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have he := T.independent (.inl l) a ha
      change AddMonoidAlgebra.coeff (T.weight (T.shared (.inl l))) a = 0 at he
      rw [he, zero_add]
      exact mem_support_iff.mp h

end
end SectionConjecture.LogBound.MarkedWindows.PhysicalTape
