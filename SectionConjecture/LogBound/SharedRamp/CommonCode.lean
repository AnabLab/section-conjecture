import SectionConjecture.LogBound.PhysicalRatios.Active

/-!
# The shared list in the ordinary ramp

Pocode 148–193 and Proof-OrdinaryRun §1. Every active term
comes from a shared column. Its ramp degree is positive and
its shutter degree vanishes.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWindows.PhysicalTape

noncomputable section

open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters Polylogarithm
open RegisterMatch FinalReturns MvPolynomial Coding Coding.OutputJets PhysicalRatios Scales
open scoped Classical

variable {V : FI} {z : Parameters} {I : Type} [Fintype I] [DecidableEq I]
  (T : PhysicalTape V z I) {a : z.model.Q →₀ ℕ}

/-- Both lists of common instructions, with all polynomial copies
and no operations from either of the two corrections. -/
def commonCode : (z.layout I).shape.Code :=
  PolynomialCopies.code z.model (z.layout I).positive (z.layout I).anchor T.q T.w

theorem common_origin (h : a ∈ (z.layout I).shape.support T.commonCode) :
    ∃ j, a ∈ (T.weight (T.shared j)).support := by
  rcases (PolynomialCopies.support z.model (z.layout I).positive (z.layout I).anchor
    T.q T.w a).mp h with ⟨o, j, hj⟩ | ⟨o, j, hj⟩
  · unfold q at hj
    cases he : address (I := I) (z := z) o j with
    | none => simp [he] at hj
    | some l => exact ⟨l, by simpa only [he, Option.elim] using hj⟩
  · cases o
    · exact ⟨.inr (.inl j), hj⟩
    · simp [w] at hj

theorem common_fixed : (z.layout I).shape.active T.commonCode T.i = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro a
  rw [Shape.mem_active]
  rintro ⟨ha, hi⟩
  obtain ⟨j, hj⟩ := T.common_origin ha
  exact mem_support_iff.mp hj (T.independent j a hi)

variable {T} {B : Band} {k : ℝ} {r r₁ r₂ : output V → ℝ} (H : T.Bounds B k r r₁ r₂)

include H in
theorem Bounds.common_controlled (h : a ∈ (z.layout I).shape.support T.commonCode) :
    T.Controlled B k r a := by
  obtain ⟨j, hj⟩ := T.common_origin h
  exact T.controlled (H.shared j) hj

include H in
theorem Bounds.common_active :
    (z.layout I).shape.active T.commonCode T.rampIndex =
      (z.layout I).shape.support T.commonCode := by
  ext a
  rw [Shape.mem_active]
  exact ⟨And.left, fun ha => ⟨ha, (H.common_controlled ha).1.ne'⟩⟩

end
end SectionConjecture.LogBound.MarkedWindows.PhysicalTape
