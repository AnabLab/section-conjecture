import SectionConjecture.LogBound.CurveAnchor.Motion
import SectionConjecture.LogBound.CurveAnchor.LegendreComparison

/-!
# Short rays on which the logarithm of the multiplier is continuous
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection
open Coefficients LegendreFamily
open Filter Set
open scoped unitInterval Topology

local notation "τ" => (2 * Real.pi * Complex.I : ℂ)

/-- An eventual condition can be imposed on every positive point of a short cut. -/
lemma all_short {P : I → Prop} (h : ∀ᶠ r in 𝓝[>] (0 : I), P r) :
    ∀ᶠ r in 𝓝[>] (0 : I), ∀ j : I, 0 < j → P (r * j) := by
  obtain ⟨u,hu,s⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (zero_lt_one : (0 : I) < 1)).mp h
  filter_upwards [Ioo_mem_nhdsGT (show 0 < u from hu)] with r hr j hj
  exact s ⟨mul_pos hr.1 hj, unitInterval.mul_le_left.trans_lt hr.2⟩

namespace Coordinate

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {D U : Hall} {e : Edge D.A U.A} {f : Pass U (line E).H} {s : D.Pt}
    (C : Coordinate e f) (a : MarkedRay U e s.toRingHom) (c : ℂ)

/-- The multiplier evaluated along the whole ray. -/
def value (j : I) : ℂ := a.ray.point j C.u

lemma value_zero : C.value a 0 = s (e.base C.u) := by
  rw [value, a.runs.start]
  rfl

lemma value_cont : Continuous (C.value a) := continuous_points.mp a.runs.cont _

lemma value_ne (j : I) : C.value a j ≠ 0 := (C.unit.map _).ne_zero

/-- The Legendre logarithm, in units of a complete turn. -/
def Z := rayLog a (C.value a) c

/-- A short ray with a continuous correction at the chosen logarithm. -/
structure Short : Prop where
  start : C.value a 0 = Complex.exp c
  corr : Continuous (fun j => offset c (C.value a j))

lemma high_Z (h : C.value a 0 = Complex.exp c) :
    Tendsto (C.Z a c) (𝓝[>] 0) high :=
  (rayLog_properties a _ c (C.value_cont a) h).2.1

variable {C a c} in
lemma Short.cont (h : C.Short a c) : ContinuousOn (C.Z a c) (Ioi 0) :=
  (a.runs.arg.mono (fun _ hi => ray_ne a hi)).add h.corr.continuousOn

/-- The ray need not start in the chosen logarithm chart away from
the face. Every sufficiently short cut is in this chart. -/
theorem short (h : C.value a 0 = Complex.exp c) :
    ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r, C.Short (cut a r hr) c := by
  have open0 : C.value a 0 / Complex.exp c ∈ Complex.slitPlane := by
    rw [h, div_self (Complex.exp_ne_zero _)]
    exact Complex.one_mem_slitPlane
  have lim := ((C.value_cont a).div_const (Complex.exp c)).continuousAt.eventually
    (Complex.isOpen_slitPlane.mem_nhds open0)
  filter_upwards [all_short (lim.filter_mono nhdsWithin_le_nhds)] with r good hr
  refine ⟨by rw [C.value_zero, ← C.value_zero a]; exact h, ?_⟩
  apply continuous_iff_continuousAt.mpr
  intro j
  have hj : C.value (cut a r hr) j / Complex.exp c ∈ Complex.slitPlane := by
    rcases eq_or_lt_of_le (show (0 : I) ≤ j from bot_le) with h' | h'
    · rw [← h', C.value_zero, ← C.value_zero a]
      exact open0
    exact good _ h'
  exact (offset_cont c hj).comp (C.value_cont _).continuousAt

end Coordinate
end SectionConjecture.LogBound.CurveAnchor.Legendre
