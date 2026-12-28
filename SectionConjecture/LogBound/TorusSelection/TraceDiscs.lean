import SectionConjecture.LogBound.TorusSelection.FramePitch

/-!
# Uniform trace radii for the two ranges of exponents

The growth constant comes from the joint family of discs. Fix the
radius multiplier once, before choosing an open, a level or a packet.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Scales.Band

open Filter

/-- Reserve the strict inequalities for both the short axis and the
linear moving cusp at the common pitch. -/
theorem trace_room (b : Band) {H : ℝ} (hH : 1 ≤ H) :
    0 < 1 / (2 * H) ∧
    ∀ᶠ k : ℝ in atTop, ∀ σ : ℝ, min b.lower (7 / 10) ≤ σ → σ ≤ 1 →
      ∀ C : ℝ, 1 ≤ C →
        H * (1 + 1 / (2 * H) * k ^ σ) < k ^ σ ∧
        H * (1 + 1 / (2 * H) * k ^ σ) < C * k := by
  have hh : 0 < H := zero_lt_one.trans_le hH
  have hlo : 0 < b.lower := half_pos (div_pos b.gamma.1 (by norm_num))
  have hp : 0 < min b.lower (7 / 10) := lt_min hlo (by norm_num)
  refine ⟨by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hp).eventually (eventually_gt_atTop (2 * H))] with k hk h
  intro σ hs hs' C hC
  have big := h.trans_le (Real.rpow_le_rpow_of_exponent_le hk hs)
  have small : k ^ σ ≤ k :=
    (Real.rpow_le_rpow_of_exponent_le hk hs').trans_eq (Real.rpow_one k)
  have he : H * (1 + 1 / (2 * H) * k ^ σ) = H + k ^ σ / 2 := by
    field_simp
  rw [he]
  have room : H + k ^ σ / 2 < k ^ σ := by linarith
  exact ⟨room, room.trans_le (small.trans (le_mul_of_one_le_left (zero_le_one.trans hk) hC))⟩

end SectionConjecture.LogBound.Scales.Band

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}
variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
variable {q : WorkingAt z} {v : BudgetAt z}

open SeedEstimates PricePlan OperandLetters

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates Schanuel.MovingFlags HodgeState Transport.PeriodCalibration
open CircleSeed Construction PassiveWindows ProductDisks PriceBounds
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds


open PriceChange.RoleSlots

variable {F : FramePages.{0}} {t : ScalarFormats}
  (cert : PriceCert v (SourceTerms.of_frames z F 6) t)

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [Algebra f.π.F ℂ] in
include cert in
/-- Both inequalities hold for every active exponent at the same
stage, with a single disc constant for all working opens. -/
theorem PriceCert.trace_discs {H : ℝ} (hH : 1 ≤ H) :
    0 < 1 / (2 * H) ∧
    ∀ᶠ i in atTop, ∀ α σ, a.r.window.admits α σ →
      let κ := (a.r.round.k i : ℝ)
      H * (1 + 1 / (2 * H) * κ ^ σ) < κ ^ σ ∧
      H * (1 + 1 / (2 * H) * κ ^ σ) < v.regime.C * κ := by
  have he : v.regime.C = cert.quote.reservation.cusp :=
    congrArg BudgetAt.C cert.quote.exact_budget
  have hC : 1 ≤ v.regime.C := by
    rw [he]
    exact le_trans (by norm_num : (1 : ℝ) ≤ 6) cert.quote.inner
  obtain ⟨pos, large⟩ := a.r.window.toBand.trace_room hH
  have hk : Tendsto (fun i => (a.r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp a.r.round.increasing.tendsto_atTop
  refine ⟨pos, ?_⟩
  filter_upwards [hk.eventually large] with i hi α σ h
  have c := a.r.window.toBand.admitted_common h
  obtain ⟨l, m, r⟩ := c.ceiling
  exact hi σ ((min_le_right _ _).trans c.floor.le) (l.trans (m.trans r).le) _ hC

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
