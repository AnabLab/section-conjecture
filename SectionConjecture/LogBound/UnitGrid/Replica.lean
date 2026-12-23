import SectionConjecture.LogBound.UnitGrid.Units
import SectionConjecture.LogBound.PhaseTests.Replica
import SectionConjecture.LogBound.MeasuredFlags.Late

/-!
# Ordinary unit tests and the private phase at a replica

Theorem 19.1 (`thm:pair5`), §23.8. Compare every request for
the same orbit index. One unit tuple is used on each receiver
and cloud index, with no dependence on an individual row.
-/

open Filter Topology MvPolynomial

namespace SectionConjecture.LogBound.UnitGrid

noncomputable section

open Flags

variable {p h d : ℕ} [Fact p.Prime]
variable {f : Targets h d} {σ : ℝ} {U : Ultrafilter ℕ} {ok : ℕ → ℕ → Prop}

/-- Data before simultaneous specialization at the finite place.
The estimate at infinity is on a finite list for a single replica. -/
structure Checks (p : ℕ) [Fact p.Prime] (f : Targets h d) (σ : ℝ)
    (U : Ultrafilter ℕ) (ok : ℕ → ℕ → Prop) where
  errors : Errors
  finite : Receivers p h d U ok
  observe : ∀ j, (∀ a, errors.cost a j < 1) →
    ∀ u : ∀ i ν, Torus p (finite.dim i ν),
      (∀ᶠ i in U, ok i j ∧ ∀ ν, finite.valid j i ν (u i ν)) →
      Nonempty (Observations f σ)

/-- The orbit and the selected cloud are unchanged. -/
def Checks.tests (z : Checks p f σ U ok) : ReplicaTests f σ U ok :=
  ⟨z.errors, z.finite.units, z.observe⟩

open PhaseTests

/-- Supply the complex part by the RMS window estimates of §21,
allowing the number of tests to depend on the replica. -/
def checks {n : ℕ} {v : UnitAddTorus (Fin n)} (hv : Averages v)
    (w : UnitAddTorus (Fin n)) (B : Batch n) (r : Receivers p h d U ok)
    (h : ∀ j : ℕ, B.Good (w + j • v) → ∀ u : ∀ i ν, Torus p (r.dim i ν),
      (∀ᶠ i in U, ok i j ∧ ∀ ν, r.valid j i ν (u i ν)) → Nonempty (Observations f σ)) :
    Checks p f σ U ok :=
  ⟨errors w B hv, r, fun j hj => h j (good hv w B j hj)⟩

variable {s : Survey} {r : s.Schedule} {g : Calibration r}

/-- At any fixed required precision, use the bounds before the
choice of phase, units, or a successful replica. -/
def Later (p : ℕ) [Fact p.Prime] (a : g.Amplitudes) (δ : ℝ) (i : ℕ)
    (f : Targets h d) (ε : ℝ) : Prop :=
  ∀ᶠ j in atTop, a.m i ≤ r.depth i →
    (∀ y, g.E i y / Amplitude.dyadic (a.m i) + Amplitude.dyadic (a.m i) ≤
      2 * Amplitude.dyadic (a.m i)) → (r.result i).success j →
        Nonempty (Checks p f (δ / 100 + ε) (r.result i).cloud ((r.result i).ok j))

/-- Use the grid bound separately at each fixed receiver. -/
theorem Later.late {a : g.Amplitudes} {δ ε : ℝ} {i : ℕ}
    (h : Later p a δ i f ε) : MeasuredFlags.Late a δ i f ε := by
  filter_upwards [h] with j hj ha he hs
  exact (hj ha he hs).map Checks.tests

end
end SectionConjecture.LogBound.UnitGrid
