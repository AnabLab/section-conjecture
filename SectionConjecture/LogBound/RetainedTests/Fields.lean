import SectionConjecture.LogBound.RetainedTests.Modes
import SectionConjecture.LogBound.Realization.Schedule

/-!
# Energy data before amplitude selection

Appendix A, Proposition A.1 (`prop:ucal`), erratum A-1,
steps 1–2, and §23.8. Use one filter and one set of fields
for all the finite tests on a schedule.
-/

namespace SectionConjecture.LogBound.RetainedTests

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds SurfaceMetric Arena Schanuel.Circuit Schanuel.CAT
open Filter Topology TopologicalSpace Metric
open scoped UpperHalfPlane
open Flags Holes

namespace Hole

variable [Digit] {w : Survey} {r : w.Schedule}

/-- At the actual squared arithmetic scale, with a single
filter chosen before the mode. No cost on a punctured cover
is part of this input. -/
structure Family (r : w.Schedule) where
  L : Ultrafilter ℕ
  large : L.toFilter ≤ atTop
  k : ℕ → ℕ
  square : ∀ i, k i = r.scale i ^ 2
  a : ℝ
  area_nonneg : 0 ≤ a
  C : ℝ
  D : ℝ
  depth : Adequate C D
  E : ℕ → ℝ
  small : Tendsto E L.toFilter (𝓝 0)
  nonneg : ∀ᶠ i in L.toFilter, 0 ≤ E i
  Γ : ℕ → Type
  [finite : ∀ i, Finite (Γ i)]
  edge : ∀ i, Γ i → Edge
  values : ∀ i j, Values (edge i j)
  bounds : ∀ᶠ i in L.toFilter, ∀ j, (edge i j).Bounds C (k i) a (E i)
  ok : ℕ → ℕ → Prop
  fixed : ∀ n, ∀ᶠ i in L.toFilter, ok i n

attribute [local instance] Family.finite

namespace Family

variable (u : Family r)

/-- Divergence of the scale used for H.9. -/
theorem grows : Tendsto (fun i => (u.k i : ℝ)) u.L.toFilter atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  apply tendsto_atTop_mono _ (r.strictMono.tendsto_atTop.mono_left u.large)
  intro i
  rw [u.square]
  exact Nat.le_self_pow (by decide) _

/-- Compute the energy record using the actual fees and
degree at each entry of the finite list. -/
def data : Holes.Data r u.L.toFilter where
  large := u.large
  k := u.k
  square := u.square
  Γ := u.Γ
  x i j := (u.values i j).field u.D (u.k i)
  C := constants u.a u.D u.area_nonneg
  H := u.D
  sep := sub_lt_self _ (by norm_num)
  rate := u.E
  vanishes := u.small
  nonneg := u.nonneg
  estimate := by
    filter_upwards [u.grows.eventually u.depth, u.bounds] with i hi hb j
    exact (u.values i j).estimate hi (Nat.cast_nonneg _) u.area_nonneg (hb j)

/-- Keep uniform energy bounds in the scalar conditions as
well. This protects all later uses of the very same mode on
other admissible lifts or phases. -/
def fields : Realization.Fields r where
  L := u.L
  E := u.data
  ok := levels u.C u.D u.a (fun i => u.k i) u.E u.ok
  fixed n := (u.fixed n).and (mode u.area_nonneg u.depth u.grows u.small u.nonneg n)

/-- Select a single mode compatible with the temperature
scale, the scalar tests and all the original field bounds. -/
theorem amplitude :
    ∃ A : u.data.calibration.Amplitudes,
      (∀ᶠ i in u.L.toFilter, Calibration.Usable (r := r) u.fields.ok i (A.m i)) ∧
      Tendsto (fun i => Amplitude.dyadic (A.m i) * Real.log (u.k i)) u.L.toFilter atTop :=
  u.data.choose u.fields.fixed

end Family

end Hole

end
end SectionConjecture.LogBound.RetainedTests
