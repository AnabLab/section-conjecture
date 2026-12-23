import SectionConjecture.LogBound.Realization.Selected
import SectionConjecture.LogBound.Realization.Orbit
import SectionConjecture.LogBound.Flags.Holes

/-!
# The geometric calculation and the replicas on one schedule

Lemma 17.1 (`lem:table`), Theorem 19.1 (`thm:pair5`), §23.8
and erratum A-1. Use one ordinary ultrafilter for the energy
normalization, both sets of rank calculations and the approximation
of the full arithmetic averages. The lift to stages is chosen here.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Realization

noncomputable section

open Flags DigitBlocks ScalarCopy MeasuredFlags Active Active.Stage
attribute [local instance] Wires.mainA Wires.mainB Wires.arcA Wires.arcB Lifts.finite

variable {F : Bands} {ε δ : ℝ} {w u v : ℕ → ℕ} {p c h d R t : ℕ}
variable {s : Survey} {r : s.Schedule} {U : Ultrafilter (Stage u v c)}

/-- The geometric calculation on the retained lifts. Only pointwise
identities on the selected slots and rank tests on the same batch
are required. The depth v is the one in the rounded sequence. -/
def GeometricTests (K : Wires F ε h d w) (D : Lifts h d)
    (band : Scales.Band) (u v : ℕ → ℕ) (R t : ℕ) (l : Filter ℕ) : Prop :=
  Orders (F.diagram ε K.P).A (F.diagram ε K.P).B w l F.exponent →
  Orders (fun k => (K.a k).A) (fun k => (K.a k).B) w l F.exponent →
  ∀ c : ℕ, 1 ≤ c → ∀ (U : Ultrafilter (Stage u v c))
    (hU : Tendsto Stage.world U.toFilter World.good), indices hU = l → PreservesZero U l →
    ∀ z : D.Sample, D.Good z l → Nonempty (OnSlots K D band U R t z)

variable [Fact p.Prime]

/-- Estimates at one fixed time. No convergence of the charts,
choice of private phase or choice of units enters these hypotheses. -/
structure Calculations (p : ℕ) [Fact p.Prime] (r : s.Schedule)
    (a : ∀ i, Rotation (r.experiment i)) (F : Bands) (ε : ℝ) (h d R t : ℕ)
    (u v : ℕ → ℕ) (δ : ℝ) {g : Calibration r} (A : g.Amplitudes) where
  K : Wires F ε h d r.scale
  fit : K.Fits u g.l
  D : Lifts h d
  reg : D.Regular g.l
  geo : GeometricTests K D s.band u v R t g.l
  replicas : K.Short u g.l → ∀ η : ℝ, 0 < η → ∀ᶠ i in g.l,
    A.m i ≤ r.depth i →
    (∀ y, g.E i y / Amplitude.dyadic (A.m i) + Amplitude.dyadic (A.m i) ≤
      2 * Amplitude.dyadic (A.m i)) →
    AtScale p (a i) (r.result i) (D.target i) (δ / 100 + η)

variable {a : ∀ i, Rotation (r.experiment i)} {L : Ultrafilter ℕ}

/-- Lift the filter of the chosen calibration and keep every vanishing
error infinitesimal at the required stages. -/
theorem Calculations.measurements
    {g : Calibration r} {A : g.Amplitudes}
    (T : Calculations p r a F ε h d R t u v δ A) (hL : g.l = L.toFilter)
    (hε : 0 < ε) (hu : StrictMono u) (hv : StrictMono v) (sq : ∀ j, u j = r.scale j ^ 2) :
    ∃ c, Nonempty (Measurements p r u v c h d R t (F.common.levels ε) F.exponent δ) := by
  obtain ⟨c, hc, h⟩ := lift_vanishing
  obtain ⟨U, hU, e, hz⟩ := h hu hv L (hL ▸ g.large)
  have e' := e.trans hL.symm
  have hz' : PreservesZero U g.l := hL.symm ▸ hz
  refine ⟨c, T.K.measurements T.D hU hz' e' A hε T.fit sq T.reg
    (fun h₁ h₂ => T.geo h₁ h₂ c hc U hU e' hz') ?_⟩
  intro short η hη
  filter_upwards [T.replicas short η hη, A.leaks] with i hi hl
  exact (hi (A.le i) hl).later A

/-- The ordinary fields and scalar conditions before choosing any
amplitude. Energy is in the units of [A] on the arithmetic scale. -/
structure Fields (r : s.Schedule) where
  L : Ultrafilter ℕ
  E : Holes.Data r L.toFilter
  ok : ℕ → ℕ → Prop
  fixed : ∀ n, ∀ᶠ i in L.toFilter, ok i n

/-- The dyadic mode works on the original filter and tends to zero
slowly enough for the logarithmic temperatures at the retained scales. -/
theorem Fields.measurements (b : Fields r)
    (hε : 0 < ε) (hu : StrictMono u) (hv : StrictMono v) (sq : ∀ j, u j = r.scale j ^ 2)
    (make : ∀ A : b.E.calibration.Amplitudes,
      (∀ᶠ i in b.L.toFilter, Calibration.Usable (r := r) b.ok i (A.m i)) →
      Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log (u i)) b.L.toFilter atTop →
      Nonempty (Calculations p r a F ε h d R t u v δ A)) :
    ∃ c, Nonempty (Measurements p r u v c h d R t (F.common.levels ε) F.exponent δ) := by
  obtain ⟨A, ha, ht⟩ := b.E.choose b.fixed
  have eq : b.E.k = u := funext fun i => (b.E.square i).trans (sq i).symm
  rw [eq] at ht
  obtain ⟨T⟩ := make A ha ht
  exact T.measurements (L := b.L) rfl hε hu hv sq

end
end SectionConjecture.LogBound.Realization
