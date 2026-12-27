import SectionConjecture.LogBound.CatalogueLevels.SingleSchedule
import SectionConjecture.LogBound.CatalogueLevels.ChartReplica
import SectionConjecture.LogBound.JointPlan.Centres
import SectionConjecture.LogBound.JointPlan.Centres.Regular

/-!
# A central frame with the charts of its successful replicas

Lemma 17.1 and Theorem 19.1 (§23.8). The rank tests and the arithmetic comparisons
use one set of ordinary distances. The loss of lifts tends to zero along the same
outer ultrafilter as the two wire bounds. Only the geometric realization requires
control of the readings away from the good set.
-/

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open MeasuredFlags OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

local instance centralFrameSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance centralFrameDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance centralFrameArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

/-- The central data on an actual schedule. The width, shape, depth exponent and time
are fixed externally. The marking accuracy works for every request and all five tests.
The late displays use the same frame as the rank computation, up to the two errors on
the full and discarded populations. -/
structure CentralFrame (S : MarkedWires.Shape) (width ε : ℝ) (R₀ t₀ : ℕ) (δ : ℝ) where
  L : Ultrafilter ℕ
  free : L.toFilter ≤ atTop
  frame : JointPlan.Frame S (2 * f.π.a) d
  fits : (frame.wires (Register.schedule u r.round).scale width ε).Fits
    (Register.retained u r.round).k L.toFilter
  loss : Tendsto (frame.law.loss frame.good) L.toFilter (𝓝 0)
  samples : frame.Samples (Register.schedule u r.round).scale width ε r.window.toBand
    (Register.retained u r.round).k (Register.retained u r.round).depth R₀ t₀ L.toFilter
  ranks : ∀ {c : ℕ} {U : Ultrafilter (Active.Stage (Register.retained u r.round).k
      (Register.retained u r.round).depth c)}
    (hU : Tendsto Active.Stage.world U.toFilter World.good)
    {y : (frame.lifts (Register.schedule u r.round).scale width ε t₀).Sample}
    (p : frame.Sampled (Register.schedule u r.round).scale width ε r.window.toBand U R₀ t₀ y),
      FromCentres hU p → RankChecks p
  Bc : ℝ
  β : ℝ
  error : ℝ
  ρ : ℝ
  ξ : ℝ
  bound : ℝ
  η : ℝ
  B_nonneg : 0 ≤ Bc
  bounded : ∀ᶠ i in L.toFilter, ∀ a j, frame.distance i a j ^ 2 ≤ Bc ^ 2
  β_nonneg : 0 ≤ β
  β_lt : β < δ / 100
  ρ_nonneg : 0 ≤ ρ
  slack : ρ < ξ
  fee : (error + ξ) * (error + ξ + 2 * Bc) ≤ (δ / 100 - β) ^ 2
  positive : 0 < η
  small : z.ε ≤ ProductDisks.Book.accuracy (η / 2) (5 * Request.count (2 * f.π.a) d)
  late : ∀ᶠ i in L.toFilter, ∀ᶠ m in atTop, (u.result (i + 2)).success m →
    Nonempty (ChartReplica place (retained u i).reports (thin u i) (result u i) m
      (frame.presentation (Register.schedule u r.round).scale width ε)
      (Register.schedule u r.round).scale t₀ frame.law frame.good frame.distance
      i (δ / 100) β error ρ bound η z)

variable {u} {S : MarkedWires.Shape} {width ε δ : ℝ} {R₀ t₀ : ℕ}

/-- Combine the samples and ranks of the frame with the witnesses for the full
population. The small exceptional mass is paid before considering the replica index. -/
def CentralFrame.scheduleLeaf (a : CentralFrame u S width ε R₀ t₀ δ) (hε : 0 < ε) :
    ScheduleLeaf u ⟨S.format width, S.format width⟩ ε R₀ t₀ δ := by
  have hw := (Register.schedule u r.round).strictMono.tendsto_atTop.mono_left a.free
  refine ⟨a.L, a.free, a.frame.wires _ _ _, a.fits, a.frame.Γ, a.frame.law, a.frame.good,
    a.frame.distance, a.β, a.Bc, a.error + a.ξ,
    a.frame.regular t₀ hε a.fits (Register.square u r.round) hw a.bounded a.loss,
    Tables.of_centres a.samples a.ranks, ?_⟩
  have ht := Lifts.eventually_transfer
    (D := a.frame.lifts (Register.schedule u r.round).scale width ε t₀)
    a.loss a.ρ_nonneg a.slack a.bound
  filter_upwards [a.late, a.bounded, ht, hw.eventually (eventually_gt_atTop 1)] with i hi hb ht hk
  filter_upwards [hi] with m hm hs
  obtain ⟨e⟩ := hm hs
  exact e.measured a.positive a.small hk a.β_nonneg a.β_lt a.B_nonneg a.fee
    (fun _ _ => dist_nonneg) hb ht

end
end SectionConjecture.LogBound.CatalogueLevels
