import SectionConjecture.LogBound.CatalogueLevels.PhysicalReadings

/-!
# A joint realization at the generic exponents of a marked layer

Proof-Selection §§4–7, Proof-Schedule §4 and erratum A-6.
After the layer is fixed one may specify arbitrary countable
exceptional sets and the finite lists of available modes. The
geometric input concerns the retained pair on this layer alone.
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

local instance realizedLayerSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance realizedLayerDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance realizedLayerArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

variable {u} {S : MarkedWires.Shape} {width δ Bc : ℝ} {R₀ t₀ N l₀ : ℕ}
  (y : PhysicalLayer u N l₀)

/-- Realization of one sequence of active exponents. The same
ordinary lifts enter the measured flags and the native programs.
The receiver exponent and mode can be used in producing the
witnesses, without entering the resulting distance comparison. -/
def Realized (S : MarkedWires.Shape) (width : ℝ) (R₀ t₀ : ℕ) (δ Bc : ℝ)
    (σ : ℕ → ℝ) : Prop :=
  ∃ (frame : JointPlan.Frame S (2 * f.π.a) d)
    (L : frame.LayerDistances (ThermalSamples.input u y.V y.free) y.g width r.window.lambda₀ σ t₀),
    y.Geometry frame L R₀ ∧
    ∀ᶠ i in y.L.toFilter, ∀ᶠ m in atTop, (u.result (i + 2)).success m →
      NativeReplica place (retained u i).reports (thin u i) (result u i) m
        (frame.presentation (Register.schedule u r.round).scale width r.window.lambda₀)
        (Register.schedule u r.round).scale t₀ frame.law frame.good L.distance
        i (δ / 100) Bc z

/-- The geometric construction need only work after the two countable
exclusions, on a diagonal sequence from the lists. In particular the
eventual availability of each fixed mode is enough. -/
theorem central (hδ : 0 < δ)
    (hB : JointPlan.Frame.distanceCap S width r.window.lambda₀ t₀ ≤ Bc)
    (he : z.ε ≤ Book.accuracy (allowance (δ / 100) Bc / 4 / 2)
      (5 * Request.count (2 * f.π.a) d))
    {E₀ : Set ℝ} (hE : E₀.Countable) {A : ℝ → Set ℝ} (hA : ∀ s, (A s).Countable)
    {ready : ℕ → ℚ → ℚ → ℕ → Prop}
    (hr : ∀ α σ : ℚ, r.window.admits α σ → ∀ n, ∀ᶠ i in y.L.toFilter, ready i α σ n)
    (h : ∀ s ∈ Active.interval r.window.toBand, s ∉ E₀ →
      ∀ a ∈ Set.Ioo r.window.lower r.window.upper, a ∉ A s →
      ∀ v : (Register.retained u r.round).RetainedPair r.window.toBand y.L ready a s,
        y.Realized S width R₀ t₀ δ Bc (fun i => (v.σ i : ℝ))) :
    Nonempty (CentralFrame u S width r.window.lambda₀ R₀ t₀ δ) := by
  obtain ⟨s, hs, hse, a, ha, hae, v, hm⟩ := y.exponents S width R₀ t₀ hE hA hr
  obtain ⟨frame, L, hg, hl⟩ := h s hs hse a ha hae v
  exact hg.central hm hδ hB he hl

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
