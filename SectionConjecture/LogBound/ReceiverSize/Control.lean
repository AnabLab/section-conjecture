import SectionConjecture.LogBound.ReceiverSize.Values

/-!
# Fixed and varying terms in the receiver sizes

Proof-OrdinaryRun §§6–9. A bound for the two arithmetic ramp
values suffices once the point constants and the time are fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ReceiverSize

noncomputable section

open OAI.NumberTheory.Transcendence Arith
open PadicSchanuel Encoding EncodingParameters Groups
open Coding.OutputJets ShutterMonomials ReceiverRamp
open VolumeComparison Puiseux ArcGates
open LocalWeights LocalWeights.UltrametricAbsoluteValue

variable {K : Type} [Field K] {N : ℕ} {g : EncodingParameters}
  (θ : K) {V : FI}
  {p : Nat.Primes} {L : Type} (l : Ramp L p N)
  (σ : K →+* completedAt (some p))
  (P : V.α → K)
open Real ShutterRoots.Marking
open scoped Classical

/-- Logarithmic sizes of the five potentially nonunit contributions. -/
structure Control (g : EncodingParameters) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  points : ∀ i, |log ‖σ (P i ^ N)‖| ≤ B
  time : |log ‖σ θ‖| ≤ B
  factorial : |log ‖(g.H : completedAt (some p))‖| ≤ B
  deep : |log ‖l.z l.u₀ ^ (l.e l.u₀ : ℕ)‖| ≤ B
  last : |log ‖l.z l.u ^ (l.e l.u : ℕ)‖| ≤ B

variable {θ l σ P} {B : ℝ}

theorem Control.bound (h : Control θ l σ P g B) (i : output V) :
    |log (magnitudes l σ P θ g i)| ≤ B := by
  have h1 : |log 1| ≤ B := by simpa using h.nonneg
  rcases i with (i | i) | i
  · exact h.points i
  · exact h1
  · fin_cases i
    · exact h.time
    · exact h1
    · exact h.last
    · exact h1
    · exact h1
    · exact h.factorial

/-- The bound is independent of the field containing the chosen roots
and of its embedding into the completion. -/
theorem fixed {F : Type} [Field F] [NumberField F] (p : Nat.Primes) (y : V.α → F)
    (t : F) (g : EncodingParameters) (C : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {K L : Type} [Field K] {N : ℕ}
      (l : Ramp L p N) (ι : F →+* K) (σ : K →+* completedAt (some p))
      (P : V.α → K), (∀ i, P i ^ N = ι (y i)) →
      |log ‖l.z l.u₀ ^ (l.e l.u₀ : ℕ)‖| ≤ C →
      |log ‖l.z l.u ^ (l.e l.u : ℕ)‖| ≤ C → Control (ι t) l σ P g B := by
  let point : (F →+* completedAt (some p)) × V.α → ℝ :=
    fun x => |log ‖x.1 (y x.2)‖|
  let time : (F →+* completedAt (some p)) → ℝ := fun ψ => |log ‖ψ t‖|
  obtain ⟨A, hA⟩ := (Set.finite_range point).bddAbove
  obtain ⟨T, hT⟩ := (Set.finite_range time).bddAbove
  let B := max (max A T) (max C |log ‖(g.H : completedAt (some p))‖|)
  have hf : |log ‖(g.H : completedAt (some p))‖| ≤ B :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hC : C ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have h0 : 0 ≤ B := (abs_nonneg _).trans hf
  refine ⟨B, h0, ?_⟩
  intro K L _ N l ι σ P hP hd hl
  refine ⟨h0, ?_, ?_, hf, hd.trans hC, hl.trans hC⟩
  · intro i
    rw [hP i]
    exact (hA (Set.mem_range_self (f := point) (σ.comp ι, i))).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · exact (hT (Set.mem_range_self (f := time) (σ.comp ι))).trans
      ((le_max_right _ _).trans (le_max_left _ _))

end
end SectionConjecture.LogBound.ReceiverSize
