import SectionConjecture.LogBound.CatalogueLevels.FullSpeed
import SectionConjecture.LogBound.CatalogueLevels.OrdinaryChoices

/-!
# The two ordinary products with all five readings at the fixed cap

Proof-PrescribedRows §5.2 and Proof-ProbeGrids §§5–6. Use the same
working radius and the same rays for the rank estimates and the
comparison with marked measurements. The tolerance does not enter
the choice of products.
-/

set_option autoImplicit false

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

local instance cappedDisplaysSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance cappedDisplaysDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance cappedDisplaysArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

variable {u} {S : MarkedWires.Shape} {width : ℝ} {N l₀ : ℕ}
  {y : PhysicalLayer u N l₀}
  {σ : ℕ → ℝ} {frame : JointPlan.Frame S (2 * f.π.a) d}

/-- The exact ordinary products of the two displays meet the cap
already chosen for the regime, uniformly over discarded lifts too.
Neither the reference speed nor the full bound needs a later choice. -/
theorem Displays.capped (g : y.Displays frame width σ) (t₀ : ℕ) :
    let w := (Register.schedule u r.round).scale
    let k := (Register.retained u r.round).k
    let ε := r.window.lambda₀
    let Q := ThermalSamples.input u y.V y.free
    let Bc := JointPlan.Frame.distanceCap S width ε t₀
    ∃ P : ℕ, P + 1 ≤ N ∧
      frame.Displayed w k P y.L.toFilter ∧
      frame.common.Room w k P y.L.toFilter ∧ frame.arc.Room w k P y.L.toFilter ∧
      ∃ L : frame.LayerDistances Q y.g width ε σ t₀,
        L.common = frame.commonProduct y.g P k σ width ε ∧
        L.arc = frame.arcProduct y.g P k σ width ε ∧
        L.AllProductCaps ∧ ProbeReadings.OrdinaryRays frame Q width ε t₀
          L.rayF L.rayE L.rayGraph L.rayV L.rayH ∧
        L.RayBounds (raySpeed S width ε t₀) ∧
        (∀ᶠ i in y.L.toFilter, ∀ a j, |L.fullDistance i a j| ≤ Bc) ∧
        ∀ δ > 0, ∀ᶠ i in y.L.toFilter,
          (∀ a j, L.distance i a j ^ 2 ≤ Bc ^ 2) ∧
          ∀ ν : Request (2 * f.π.a) d,
            (∀ j a, a ∈ frame.good i →
              |L.fullProbe i ν j a - L.distance i a (Reference.probe ν j)| ≤
                allowance (δ / 100) Bc / 2) ∧
            (∀ j a, |L.fullProbe i ν j a| ≤ Bc) := by
  intro w k ε Q Bc
  obtain ⟨P, hp, hd, hm, ha, L, h₁, h₂, hc, ho, hr⟩ := g.ordinary t₀
  refine ⟨P, hp, hd, hm, ha, L, h₁, h₂, hc, ho, hr, ?_, ?_⟩
  · exact L.fullDistance_at_speed r.window.positive g.fits (Register.square u r.round) hc hr
  intro δ hδ
  exact L.marked_bounds_at_speed (div_pos hδ (by norm_num)) r.window.positive
    g.fits (Register.square u r.round) hc hr le_rfl

end PhysicalLayer

end
end SectionConjecture.LogBound.CatalogueLevels
