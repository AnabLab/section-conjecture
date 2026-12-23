import SectionConjecture.LogBound.Hubs.Decay
import SectionConjecture.LogBound.Hubs.Rows

/-!
# Rows from Laurent series with bounded right inverses

In the application of Corollary 23.5 (`cor:orduse`) to matched
rows the scored pivots supply right inverses at all tuples.
This constructor takes the coefficient decay and this right
inverse estimate as its only analytic hypotheses.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.ThermalPrice PadicSchanuel.LocalWeights
open Tensor Tensor.Flat UltrametricAbsoluteValue
open scoped Matrix

open UnitGrid Laurent Schanuel.Presentation

variable {p b : ℕ} [Fact p.Prime] {ι D X : Type}
  [Fintype D] [Nonempty D] [DecidableEq D] [Fintype X] [Nonempty X]
  {θ A B c : ℝ}

/-- A matched row from a uniformly convergent expansion on the torus. -/
def Row.ofExpansion (P : NonarchimedeanPrice ℂ_[p] θ) (s : Side)
    (L : Layout Plane X) {e : ι → Fin b → ℤ} {M : ι → Matrix D X ℂ_[p]}
    {T : Torus p b → Matrix D X ℂ_[p]} (h : Expansion e M T A) (hB : 0 < B)
    (hi : ∀ z, ∃ R : Matrix X D ℂ_[p], T z * R = 1 ∧ EntrywiseNormBound R B) :
    Row p b where
  D := D
  X := X
  θ := θ
  P := P
  side := s
  cloud := L
  T := T
  approx := h.approximable
  cont := h.uniform
  B := max A B
  pos := hB.trans_le (le_max_right ..)
  bound z := (h.entry z).mono (le_max_left ..)
  inverse z := by
    obtain ⟨R, he, hr⟩ := hi z
    exact ⟨R, he, hr.mono (le_max_right ..)⟩

/-- Exponential decay as in Lemma 23.4. The right inverse bound
can be taken independently of the constant in the coefficient
estimate. -/
def Row.ofDecay (P : NonarchimedeanPrice ℂ_[p] θ) (s : Side) (L : Layout Plane X)
    {M : (Fin b → ℤ) → Matrix D X ℂ_[p]} (h : Decays M A c) (hc : 0 < c)
    (hB : 0 < B) (hi : ∀ z, ∃ R : Matrix X D ℂ_[p],
      series id M z * R = 1 ∧ EntrywiseNormBound R B) : Row p b :=
  Row.ofExpansion P s L (h.expansion hc id) hB hi

end
end SectionConjecture.LogBound.Hubs
