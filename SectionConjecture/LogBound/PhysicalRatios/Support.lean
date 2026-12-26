import SectionConjecture.LogBound.MarkedWindows.PhysicalTape

/-!
# Origin of the monomials on both physical lists

Trperiod 878–935 and pocode 148–193. Unpack the support of the full
layout, including its duplicated polynomial positions. Monomials on
either step come from one of the three original lists. A monomial
independent of the shutter can only come from the shared list.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWindows.PhysicalTape

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding Polylogarithm
open RegisterMatch FinalReturns MvPolynomial Coding.OutputJets
open scoped Classical

variable {V : FI} {z : Parameters} {I : Type} [Fintype I] [DecidableEq I]
  (T : PhysicalTape V z I) {a : z.model.Q →₀ ℕ}

omit [Fintype I] [DecidableEq I] in
private theorem from_shared {o : z.model.O} {j : z.model.S} (h : a ∈ (T.q o j).support) :
    ∃ l, a ∈ (T.weight (T.shared l)).support := by
  unfold q at h
  cases he : address (I := I) (z := z) o j with
  | none => simp [he] at h
  | some l => exact ⟨l, by simpa only [he, Option.elim] using h⟩

theorem stationary (s : Bool) (ha : a T.i = 0)
    (h : a ∈ (z.layout I).shape.support (T.step s)) :
    ∃ l, a ∈ (T.weight (T.shared l)).support := by
  rcases (PolynomialCopies.support z.model (z.layout I).positive (z.layout I).anchor
    (T.base s + correction (z.layout I) T.r) T.w a).mp h with ⟨o, j, hj⟩ | ⟨o, j, hj⟩
  · rw [Pi.add_apply, Pi.add_apply] at hj
    have hc : a ∉ (correction (z.layout I) T.r o j).support := by
      intro hm
      unfold correction at hm
      cases he : (z.layout I).slots j with
      | inl b => simp [he] at hm
      | inr b =>
        rw [he, Sum.elim_inr] at hm
        rcases b with ⟨b, _ | i | i⟩ <;> split at hm <;>
          simp only [Sum.elim_inl, Sum.elim_inr, support_zero, Finset.notMem_empty] at hm
        exact (T.active_first i hm).ne' ha
    have hd : a ∈ (T.base s o j).support := by
      rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        not_not.mp (mt mem_support_iff.mpr hc), add_zero] at hj
      exact mem_support_iff.mpr hj
    cases s
    · exact T.from_shared hd
    · have he : a ∉ (T.added o j).support := fun h => (T.active_second _ _ h).ne' ha
      change a ∈ (T.q o j + T.added o j).support at hd
      rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        not_not.mp (mt mem_support_iff.mpr he), add_zero] at hd
      exact T.from_shared (mem_support_iff.mpr hd)
  · cases o
    · exact ⟨.inr (.inl j), hj⟩
    · simp [w] at hj

theorem from_lists (s : Bool) (ha : a ∈ (z.layout I).shape.support (T.step s)) :
    (∃ j, a ∈ (T.weight (T.shared j)).support) ∨ (∃ j, a ∈ (T.r j).support) ∨
      s = true ∧ ∃ j, a ∈ (T.weight (T.second j)).support := by
  by_cases h : a T.i = 0
  · exact .inl (T.stationary s h ha)
  · exact .inr ((T.moving s a).mp (by rw [Shape.mem_active]; exact ⟨ha, h⟩))

end
end SectionConjecture.LogBound.MarkedWindows.PhysicalTape
