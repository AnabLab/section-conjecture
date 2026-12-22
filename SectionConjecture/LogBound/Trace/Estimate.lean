import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.TorusIntegral
import Mathlib.Topology.Semicontinuity.Basic
/-!
# The trace of a bounded plurisubharmonic function

Theorem 22.3 (`thm:trace`), addendum Proposition 41. Work in the Lie
coordinates of the proof. A real basis gives the lattice. The compact sets
are represented by compact sets of lifts, with membership taken modulo
the lattice. For the divisor we use precisely its analytic properties from
Step 1 of the addendum. In particular the bound on the curvature is
independent of L.
-/

open Filter MeasureTheory Set Topology

namespace SectionConjecture.LogBound.Trace

noncomputable section

variable {g : ℕ}

/-- Lie coordinates on the universal cover. -/
abbrev Space (g : ℕ) := Fin g → ℂ

/-- A real basis, with the integer span as the period lattice. -/
abbrev Basis (g : ℕ) := (Fin (2 * g) → ℝ) ≃L[ℝ] Space g

/-- The period attached to an integral coordinate vector. -/
def period (B : Basis g) (n : Fin (2 * g) → ℤ) : Space g := B fun i => (n i : ℝ)

/-- A lifted function on the complex torus. -/
def Periodic (B : Basis g) (f : Space g → ℝ) : Prop :=
  ∀ n, Function.Periodic f (period B n)

/-- Plurisubharmonicity on an open set, by the local submean inequality
on complex lines. The functions in the trace estimate are locally bounded.
The continuous one-variable predicate in OAI `Analysis/Harmonic/Subharmonic`
would impose continuity in place of upper semicontinuity. -/
def PshOn (f : Space g → ℝ) (U : Set (Space g)) : Prop :=
  UpperSemicontinuousOn f U ∧ ∀ x ∈ U, ∀ v : Space g,
    ∀ᶠ r in 𝓝[>] (0 : ℝ), f x ≤ Real.circleAverage (fun z : ℂ => f (x + z • v)) 0 r

/-- Squared Euclidean norm in the curvature correction. -/
def square (x : Space g) : ℝ := ∑ i, Complex.normSq (x i)

/-- Analytic hypotheses on the depth in Theorem 22.3. For a divisor, U is
the lifted complement, b the negative log norm in a smooth metric. The last
field is the upper curvature bound on b used in addendum Proposition 41,
Step 1. No value of b on the divisor is used. -/
structure Depth (B : Basis g) (U : Set (Space g)) (b : Space g → ℝ) : Prop where
  isOpen : IsOpen U
  invariant : ∀ n x, x + period B n ∈ U ↔ x ∈ U
  periodic : ∀ n x, x ∈ U → b (x + period B n) = b x
  nonneg : ∀ x ∈ U, 0 ≤ b x
  continuous : ContinuousOn b U
  sublevel : ∀ r : ℝ, IsClosed {x | x ∈ U ∧ b x ≤ r}
  curvature : ∃ C : ℝ, 0 ≤ C ∧ PshOn (fun z => -b z + C * square z) U

/-- The inverse images under multiplication by m of the class of a,
one per residue vector. -/
def lift (B : Basis g) (m : ℕ) (a : Space g) (i : Fin (2 * g) → Fin m) : Space g :=
  (m : ℝ)⁻¹ • (a + B (fun j => ((i j).val : ℝ)))

/-- Angular average over the product of g circles of radius exp(−K)
in the chart coordinates, with total mass one. -/
def average (K : ℝ) (f : Space g → ℝ) : ℝ :=
  ((2 * Real.pi) ^ g)⁻¹ * ∫ θ in Icc (0 : Fin g → ℝ) (fun _ => 2 * Real.pi),
    f (torusMap 0 (fun _ => Real.exp (-K)) θ)

/-- The positive part is taken relative to the supremum on C. The
normalization is by the full fibre, even when few of its points lie in D. -/
def deficit (B : Basis g) (D C : Set (Space g)) (κ : Space g → Space g)
    (K : ℝ) (m : ℕ) (a : Space g) (f : Space g → ℝ) : ℝ := by
  classical
  exact ((m : ℝ) ^ (2 * g))⁻¹ * ∑ i : Fin (2 * g) → Fin m,
    if ∃ n, lift B m a i + period B n ∈ D then
      average K fun Δ => max ((⨆ y : C, f y) - f (lift B m a i + κ Δ)) 0
    else 0

/-- **Open, needs further decomposition.** Theorem 22.3, (22.4)
(`eq:trace`), addendum Proposition 41 (`prop:T223`). Uniform in the
bounded function, the order and the fibre. The chart is the lift of the
chart at zero. A function built by averaging over a finite étale cover
enters only via its descended plurisubharmonic mean. -/
theorem estimate (hg : 0 < g) {B : Basis g} {U : Set (Space g)} {b : Space g → ℝ}
    (hb : Depth B U b) {D C : Set (Space g)}
    (hD : IsCompact D) (hDU : D ⊆ U) (hC : IsCompact C) (hCU : C ⊆ U) (hne : C.Nonempty)
    (κ : Space g → Space g) (hκ : AnalyticAt ℂ κ 0) (hz : κ 0 = 0)
    (hinv : Function.Bijective (fderiv ℂ κ 0)) :
    ∃ C₀ K₀ L₀ : ℝ, 0 < C₀ ∧ 0 < K₀ ∧ 0 < L₀ ∧
      ∀ K ≥ K₀, ∀ L ≥ L₀, ∀ m : ℕ, 1 ≤ m → ∀ a : Space g, ∀ f : Space g → ℝ,
        Periodic B f → PshOn f {x | x ∈ U ∧ b x < L} →
        (∀ x ∈ U, b x < L → |f x| ≤ 1) →
        deficit B D C κ K m a f ≤
          C₀ / L * (1 + max (K - Real.log m) 0 / (m : ℝ) ^ 2) := by
  sorry

end

end SectionConjecture.LogBound.Trace
