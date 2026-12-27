import SectionConjecture.LogBound.CatalogueLevels.CentralFrame
import SectionConjecture.LogBound.CatalogueLevels.NativeReplica

/-!
# A common central frame at the original source scales

Theorem 19.1, trchoice 425–442 and Proof-NativePanel §3. The full-lift
cap Bc and the tolerance fix all allowances. A single regime meeting this
accuracy can therefore serve every selected schedule.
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

local instance nativeFrameSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance nativeFrameDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance nativeFrameArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

variable {u} {S : MarkedWires.Shape} {width ε δ Bc : ℝ} {R₀ t₀ : ℕ}

/-- Only the physical estimates depend on this particular schedule. In particular
the choice of regime can be made with `nativeRegime_small` before the lists. -/
theorem CentralFrame.of_native (hδ : 0 < δ) (hB : 0 ≤ Bc)
    (he : z.ε ≤ Book.accuracy (allowance (δ / 100) Bc / 4 / 2)
      (5 * Request.count (2 * f.π.a) d))
    (L : Ultrafilter ℕ) (hL : L.toFilter ≤ atTop)
    (frame : JointPlan.Frame S (2 * f.π.a) d)
    (fits : (frame.wires (Register.schedule u r.round).scale width ε).Fits
      (Register.retained u r.round).k L.toFilter)
    (loss : Tendsto (frame.law.loss frame.good) L.toFilter (𝓝 0))
    (samples : frame.Samples (Register.schedule u r.round).scale width ε r.window.toBand
      (Register.retained u r.round).k (Register.retained u r.round).depth R₀ t₀ L.toFilter)
    (ranks : ∀ {c : ℕ} {U : Ultrafilter (Active.Stage (Register.retained u r.round).k
      (Register.retained u r.round).depth c)}
      (hU : Tendsto Active.Stage.world U.toFilter World.good)
      {y : (frame.lifts (Register.schedule u r.round).scale width ε t₀).Sample}
      (p : frame.Sampled (Register.schedule u r.round).scale width ε r.window.toBand U R₀ t₀ y),
        FromCentres hU p → RankChecks p)
    (bounded : ∀ᶠ i in L.toFilter, ∀ a j, frame.distance i a j ^ 2 ≤ Bc ^ 2)
    (late : ∀ᶠ i in L.toFilter, ∀ᶠ m in atTop, (u.result (i + 2)).success m →
      NativeReplica place (retained u i).reports (thin u i) (result u i) m
        (frame.presentation (Register.schedule u r.round).scale width ε)
        (Register.schedule u r.round).scale t₀ frame.law frame.good frame.distance
        i (δ / 100) Bc z) :
    Nonempty (CentralFrame u S width ε R₀ t₀ δ) := by
  have hσ : 0 < δ / 100 := by positivity
  let e := allowance (δ / 100) Bc
  have hp : 0 < e := allowance_pos hσ hB
  refine ⟨⟨L, hL, frame, fits, loss, samples, ranks, Bc, δ / 100 / 2, e, e / 2,
    e, 2 * Bc, e / 4, hB, bounded, (half_pos hσ).le, half_lt_self hσ,
    (half_pos hp).le, half_lt_self hp, allowance_fee hσ hB, by positivity, he, ?_⟩⟩
  filter_upwards [late, bounded] with i hi hb
  filter_upwards [hi] with m hm hs
  exact (hm hs).charts hσ hB he hb

end
end SectionConjecture.LogBound.CatalogueLevels
