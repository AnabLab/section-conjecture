import SectionConjecture.LogBound.FiveReadings
import SectionConjecture.LogBound.RankTable

/-!
# Passing from (17.3) to the obstruction

A finite receiving calculation can approximate the limiting geometric one.
We allow δ on the squared anchor distances as well as on the RMS distances,
so no compactness assertion for receiving points or their spaces is needed.
-/

namespace SectionConjecture.LogBound

open Test

/-- The numerator form of Lemma 15.2 (`lem:source`) on the five geometric
flags. The uniform constant C bounds the squared distance to cold. The
distance bound D can depend on the reading time t. -/
structure Source (t C D : ℝ) (m : Test → ℝ) (g : Test → Reading) : Prop where
  dist : ∀ j, (g j).rms ≤ D
  lower : ∀ j, (g j).value ≤ 2 * t * m j
  upper : ∀ j, 2 * t * m j ≤ (g j).value + C

/-- The one-sided comparisons (17.3) (`eq:comparisons`) with a tolerance.
One receiving family per request must handle all five tests. -/
structure Compared (δ : ℝ) (g p : Test → Reading) : Prop where
  anchor : ∀ j, |(p j).anchorSq - (g j).anchorSq| ≤ δ
  forward : ∀ j, j ≠ V → (p j).rms ≤ (g j).rms + δ
  reverse : (g V).rms ≤ (p V).rms + δ

variable {t C D δ : ℝ} {m : Test → ℝ} {g p : Test → Reading}

theorem Compared.value_le (hc : Compared δ g p) (hs : Source t C D m g)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (j : Test) (hj : j ≠ V) :
    (g j).value ≤ (p j).value + (2 * D + 2) * δ := by
  have hp := pow_le_pow_left₀ (p j).nonneg (hc.forward j hj) 2
  have ha := (abs_le.mp (hc.anchor j)).1
  unfold Reading.value
  linarith only [hp, ha, mul_le_mul_of_nonneg_right (hs.dist j) hδ,
    mul_le_mul_of_nonneg_right hδ' hδ]

theorem Compared.reverse_value (hc : Compared δ g p) (hs : Source t C D m g)
    (hδ : 0 ≤ δ) :
    (p V).value ≤ (g V).value + (2 * D + 2) * δ := by
  have hp := mul_le_mul_of_nonneg_right hc.reverse (g V).nonneg
  have ha := (abs_le.mp (hc.anchor V)).2
  unfold Reading.value
  linarith only [hp, ha, hδ, mul_le_mul_of_nonneg_right (hs.dist V) hδ,
    sq_nonneg ((p V).rms - (g V).rms)]

/-- The error in the five-reading inequality. The upper estimate for
the receiving RMS is used only on the four positive terms. -/
theorem Source.combine (hs : Source t C D m g) (hc : Compared δ g p) (hr : Realized p)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    2 * t * (m H + m F + m E + m graph - m V) ≤ 4 * C + 5 * (2 * D + 2) * δ := by
  have h (j : Test) (hj : j ≠ V) :
      2 * t * m j ≤ (p j).value + (2 * D + 2) * δ + C :=
    (hs.upper j).trans (add_le_add_left (hc.value_le hs hδ hδ' j hj) C)
  linarith only [h H (by decide), h F (by decide), h E (by decide), h graph (by decide),
    hr.five, hc.reverse_value hs hδ, hs.lower V]

namespace Readings

variable {h d R : ℕ} {α : Type} (a : Readings h d α)

/-- Geometric lengths after the shear cancellation in Lemma 17.3
(`lem:inclusion`). E and Λ each give a full register. -/
def lengths (ν : Request h d) : Test → ℝ
  | .H => a.H
  | .F => a.F
  | .E => a.allA
  | .graph => a.allB
  | .V => a.V ν

/-- The comparison with one common table of lengths, as required in
Theorem 17.4 (`thm:short`). -/
def Comparisons (t C D δ : ℝ) : Prop :=
  ∀ ν, ∃ g p, Source t C D (a.lengths ν) g ∧ Compared δ g p ∧ Realized p

variable {a} {ε η : ℝ} {b : Charges}

theorem Comparisons.combined (hx : a.Comparisons t C D δ)
    (ht : 0 < t) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (he : 4 * C + 5 * (2 * D + 2) * δ ≤ 2 * t * ε) : a.Combined ε := by
  intro ν
  obtain ⟨_, _, hs, hc, hr⟩ := hx ν
  have h := le_of_mul_le_mul_left ((hs.combine hc hr hδ hδ').trans he)
    (by positivity : 0 < 2 * t)
  simp only [lengths] at h
  linarith only [h]

end Readings
end SectionConjecture.LogBound
