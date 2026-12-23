import SectionConjecture.LogBound.RankTests.Average
import SectionConjecture.LogBound.MeasuredFlags.States

/-!
# The jet tests on the original outer ultrafilter

Lemma 17.1. The averages of the numerical expressions may converge
with either sign of the error. All measurements are on the same
given ensemble.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.RankTests

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups
open ScalarCopy Register Ranks

open Active Stage MeasuredFlags Flags ScalarCopy.Labels

variable {u v w : ℕ → ℕ} {c R : ℕ} {U : Ultrafilter (Stage u v c)}
variable {I J : FI} {r : ℕ → Registers}
variable [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
variable {p : Labels (fun j => (r (w j)).f) I J} {P : States r w u v c}
variable {d : Side} {z : ℝ} {hU : Tendsto Stage.world U.toFilter World.good}

/-- An estimate on the first list. Only the column calculations
and convergence of a real expression are required. -/
def Primary (d : Side) (R : ℕ) (U : Ultrafilter (Stage u v c))
    (p : Labels (fun j => (r (w j)).f) I J) (P : States r w u v c)
    (X : Restrictions (fun k => (r k).A)) (z : ℝ) : Prop :=
  ∃ (D : FI) (e : Chart p.left D (along w X)) (a : Stage u v c → ℝ),
    Tendsto a U.toFilter (𝓝 z) ∧ ∀ᶠ q in U.toFilter,
      let : World := q.world
      ∃ (_ : Finite (columns D).E) (s : p.Batch u q.i c),
        piece P q = s.bundle ∧ d.average s (e.fullTest s d R) (a q)

/-- An estimate on the second list, on the same measured ensemble. -/
def Scalar (d : Side) (R : ℕ) (U : Ultrafilter (Stage u v c))
    (p : Labels (fun j => (r (w j)).f) I J) (P : States r w u v c)
    (Y : Restrictions (fun k => (r k).B)) (z : ℝ) : Prop :=
  ∃ (D : FI) (e : Chart p.right D (along w Y)) (a : Stage u v c → ℝ),
    Tendsto a U.toFilter (𝓝 z) ∧ ∀ᶠ q in U.toFilter,
      let : World := q.world
      ∃ (_ : Finite (columns D).E) (s : p.Batch u q.i c),
        piece P q = s.bundle ∧ d.average s (e.scalarTest s d R) (a q)

/-- Recover a bound on any simultaneous limit of first-list readings. -/
theorem Primary.sound {X : Restrictions (fun k => (r k).A)} (b : Primary d R U p P X z)
    (x : Values P hU) : d.bounds (x.m X) z := by
  obtain ⟨D, e, a, ha, h⟩ := b
  apply Side.bounds.limit (x.first X) ha
  filter_upwards [h, hU.eventually e.bij, hU.eventually e.first] with q t he hf
  let : World := q.world
  obtain ⟨fd, s, hs, ht⟩ := t
  change d.bounds (ambient (piece P q) (along w X)) (a q)
  rw [hs]
  exact e.ambient_bounds (he q.i) (hf q.i) ht

/-- Recover a bound on any simultaneous limit of scalar readings. -/
theorem Scalar.sound {Y : Restrictions (fun k => (r k).B)} (b : Scalar d R U p P Y z)
    (x : Values P hU) : d.bounds (x.n Y) z := by
  obtain ⟨D, e, a, ha, h⟩ := b
  apply Side.bounds.limit (x.second Y) ha
  filter_upwards [h, hU.eventually e.bij, hU.eventually e.second] with q t he hf
  let : World := q.world
  obtain ⟨fd, s, hs, ht⟩ := t
  change d.bounds (scalars (piece P q) (along w Y)) (a q)
  rw [hs]
  exact e.scalar_bounds (he q.i) (hf q.i) ht

end
end SectionConjecture.LogBound.RankTests
