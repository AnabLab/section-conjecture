import SectionConjecture.LogBound.RowMean.Arch
import SectionConjecture.LogBound.RowTests.Receiver
import SectionConjecture.LogBound.RowLaws.Parameters

/-!
# One marked block and its comparison units

Equations (23.1)–(23.3), [S], lines 6836–7006, and
VolumeComparison.Clock in the pinned formalization.
-/

namespace SectionConjecture.LogBound.PriceRows

noncomputable section

open MeasureTheory ProbabilityTheory Filter JointPlan RowLaws
open OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts Arith VolumeComparison
open scoped EmbeddingLaw OAI.Analysis.Harmonic
open Flags.PhaseTests

open Puiseux Schanuel.Presentation Volume RowMean Schanuel.ThermalPrice

/-- The temperature depends only on the cloud. The signal is
rescaled at the specified replica, as in [S], §8. -/
abbrev units {k : ℝ} (hk : 2 ≤ k) (b j : ℕ) : VolumeComparison.Level where
  k := k
  lam := VolumeComparison.tick b
  R := PeriodBounds.signal k j
  k_ge := hk
  lam_pos := VolumeComparison.tick_pos b
  lam_le := tick_le_signal hk j b

/-- One block of marks with common comparison parameters. All
marks have the same restricted embedding, budget and cutoff.
The presentation and the scored variables can differ by mark. -/
structure Suite {k : ℝ} (hk : 2 ≤ k) (b j : ℕ) where
  K : Type
  [field : Field K]
  [number : NumberField K]
  ι : K →+* qbar
  J : Type
  [finite : Fintype J]
  e : J → ℕ+
  s : GrowthBudget K e
  S : J → ℝ
  N : ℝ
  Z : ℝ
  one : 1 ≤ Z
  n : ℕ
  pos : 0 < n
  M : Fin n → PortLayout
  Y : Fin n → Finset ℝ
  Q : Fin n → Type
  C : Fin n → Type
  [rows : ∀ v, Fintype (Q v)]
  [cols : ∀ v, Fintype (C v)]
  [inhabited : ∀ v, Nonempty (C v)]
  T : ∀ v, VolumeComparison.Test (M v) (Y v) (Q v) (C v) J K
  bounded : ∀ v, (T v).TestBound (units hk b j) N S s

attribute [local instance] Suite.field Suite.number Suite.finite
  Suite.rows Suite.cols Suite.inhabited

variable {k : ℝ} {hk : 2 ≤ k} {b j : ℕ} (a : Suite hk b j)

/-- Original first moment allowance, prior to the price of
the working and receiving conditions. -/
def Suite.allowance (A : ℝ) := 5 * a.Z * a.s.rate (units hk b j) a.N a.S A

/-- Common geometric score, computed before any embedding or
angle is drawn and shared between the two comparisons. -/
def Suite.target (r : Roof qbar Set.univ) :=
  score (units hk b j).R fun v =>
    (a.T v).target r.bench a.ι a.e (units hk b j).lam a.S

/-- The coefficient field for the original law contains all
the roots needed in the archimedean estimate. -/
theorem Suite.roots (v : a.J) : ∃ ζ : qbar, IsPrimitiveRoot ζ (a.e v : ℕ) :=
  HasEnoughRootsOfUnity.exists_primitiveRoot qbar _

end
end SectionConjecture.LogBound.PriceRows
