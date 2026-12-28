import SectionConjecture.LogBound.PriceChange.InsideCommon
import SectionConjecture.LogBound.PriceChange.TimeCharge

/-!
# One local majorant for the two preparations

Trchoice 34–72. The frame, the inverse chart and the arc each have
a common bound before the lift and the marking are chosen. Pay for
their sum once, including the dimension and the truncation losses
at infinity. The same frame also pays for the scalar cusp.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds Puiseux Arith
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open LeafGates MovingGates
open scoped Grid Alphabet Classical BigOperators

local instance priceRateSky : InterpolationSystem := recovery.sky

variable {K : Type} [Field K] [NumberField K]

open PriceChange OperandCosts
open CompositeHeights (Airy)


namespace Wire

/-- A common price for any number of routes using one frame
majorant, one inverse-chart majorant and one arc majorant. -/
def allowance (frame inverse arc : Airy qbar) {k d : ℝ} (hk : 1 ≤ k) (hd : 0 ≤ d) :
    Airy qbar :=
  let hi := Real.log_nonneg hk
  arc + ((inverse + Airy.arch 1 zero_le_one) + (Airy.arch d hd + frame) +
    Airy.arch (2 * (1 + Real.log k)) (by positivity))

variable (frame inverse arc : Airy qbar) {k d : ℝ} (hk : 1 ≤ k) (hd : 0 ≤ d)

theorem allowance_budget {w C B : ℝ} (hw : Emb.Budget frame.val w)
    (hc : Emb.Budget inverse.val C) (hb : Emb.Budget arc.val B) :
    Emb.Budget (allowance frame inverse arc hk hd).val
      (B + (C + 1 + (d + w) + 2 * (1 + Real.log k))) := by
  have hi := Real.log_nonneg hk
  exact hb.add (((hc.add (Emb.budget_arch zero_le_one)).add ((Emb.budget_arch hd).add hw)).add
    (Emb.budget_arch (by positivity)))

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {p : Wire L ℓ σ} {D H c t M : ℝ} {m n₀ C₀ : ℕ} (e : p.Issued k D H c t M m n₀ C₀)

theorem Issued.allowance_le (hgeo : geo (fun _ : e.I => 1) (fun _ => 1) ≤ d)
    (hw : ∀ v, p.w.s v ≤ frame v) (hc : ∀ v, e.C v ≤ inverse v)
    (hb : ∀ v, e.B v ≤ arc v) (v : Emb qbar) :
    p.v.s v ≤ allowance frame inverse arc hk hd v := by
  rw [e.after]
  change e.B v + (e.C v + v.arch 1 + (v.arch _ + p.w.s v) + v.arch (Real.log _)) ≤
    arc v + (inverse v + v.arch 1 + (v.arch d + frame v) + v.arch (2 * (1 + Real.log k)))
  exact add_le_add (hb v) (add_le_add
    (add_le_add (add_le_add (hc v) le_rfl) (add_le_add (v.arch_mono hgeo) (hw v)))
    (v.arch_mono (MovingGates.LocalPrice.truncation e.n hk e.degree)))

end Wire

namespace MarkedArray

local instance priceRateRecentering : GlobalRecentering := GlobalRecentering.holds
attribute [local instance] Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
    {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {h d : ℕ} {Γ : Type} [Fintype Γ] {m : Request h d → Test → ℕ+}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
    {e : Request h d → Test → ℝ} {M : Z → ℕ}
    {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
    (v : MarkedArray a ι w η J α e G M entry) (i : Request h d × Test)

open Plant.Readings (count)

namespace Installation

variable {v i} {Y : Type} {o : ℕ}

namespace ChartRoute

variable (d₁ : ChartRoute v i Y K o)


variable {g X W T₀ d₀ : ℝ} (frame inverse arc : Airy qbar)
    (hk : 1 ≤ k) (hd : 0 ≤ d₀)

include hk hd in
/-- The same price pays both axes of each preparation. Only the
selected scalar cusp can have a nonzero seed slope. -/
theorem axes_of_issued {D H c t m₁ : ℝ} {m₂ n₀ C₀ : ℕ}
    (ev : ∀ j u, ((v.pairAt i j).moving.r u).Issued k D H c t m₁ m₂ n₀ C₀)
    (hgeo : ∀ j u, geo (fun _ : (ev j u).I => 1) (fun _ => 1) ≤ d₀)
    (hw : ∀ j u ξ, ((v.pairAt i j).moving.r u).w.s ξ ≤ frame ξ)
    (hc : ∀ j u ξ, (ev j u).C ξ ≤ inverse ξ)
    (hb : ∀ j u ξ, (ev j u).B ξ ≤ arc ξ)
    (hs : ∀ j ξ, (v.pairAt i j).scalar.P.w.s ξ ≤ frame ξ)
    {w₀ C B₀ : ℝ} (pf : Emb.Budget frame.val w₀)
    (pc : Emb.Budget inverse.val C) (pb : Emb.Budget arc.val B₀)
    (y : Y)
    (paid : AxisCharge g X W (B₀ + (C + 1 + (d₀ + w₀) + 2 * (1 + Real.log k))) T₀) :
    d₁.AxisPaid y g X W T₀ := by
  have h := Wire.allowance_budget frame inverse arc hk hd pf pc pb
  constructor
  · refine ⟨_, ?_, paid.of_le h.cost⟩
    intro j
    apply Paired.onVariable_of_all
    intro u ξ
    exact (ev j u).allowance_le frame inverse arc hk hd (hgeo j u)
      (hw j u) (hc j u) (hb j u) ξ
  · intro _
    refine ⟨frame, hs, paid.of_le (pf.cost.trans ?_)⟩
    linarith [Real.log_nonneg hk, pc.cost_nonneg, pb.cost_nonneg]

end ChartRoute
end Installation
end MarkedArray

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
