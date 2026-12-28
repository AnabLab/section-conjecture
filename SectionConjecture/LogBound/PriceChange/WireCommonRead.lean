import SectionConjecture.LogBound.LocalSplitting.CommonWire
import SectionConjecture.LogBound.PriceChange.MovingBudget

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts MovingGates Specialize
open HodgeBounds.FourierGates
open HodgeBounds.CompositeHeights (Airy)
open Transport HodgeBounds.DiagramBounds LocalSplitting
open scoped Grid Alphabet Classical

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (p : Wire L ℓ σ)
  {I : Type} [Fintype I] {d : Axes p.A} {v : Option Nat.Primes}
  {K : Type} [Field K] [NumberField K]

/-- On an actual common wire the field test, input field, and strict
wire price suffice at every visit, including repeated vertices. -/
theorem common_read (E : IntermediateField ℚ qbar) (δ : I → p.A)
    (hd : ∀ i, δ i ∈ d.free)
    (f : Axes.Increments p.U I) (hf : f.Feasible)
    (hs : p.s = (Axes.common E p.e δ hd).plug f)
    (C B : Airy qbar) (n : ℕ) (T : Option Nat.Primes → Finset p.A)
    (hv : p.v = p.s.after I p.w C B n T)
    (hC : ∀ o, hf.lowest o ≤ C o) (hT : ∀ i, δ i ∉ T v)
    {ω : qbar →+* completedAt v} {z : p.A → completedAt v} {r : p.A → ℝ}
    (hσ : p.e d.sigma = 1) (hκ : p.e d.cusp = p.M.e)
    (hz : ∀ j, ‖z j‖ = rad p.e r j)
    (hδ : ∀ i, 2 * chartDepth I 0 1 ≤ r (δ i))
    (φ : K →+* qbar) (D : ℕ)
    (cover : ↑p.routeTest ⊆ Set.range φ) (inputs : p.InputsOver φ)
    (paid : ∀ j, (p.wireBudget φ D).h v (ω.comp φ) j < r j / 2) :
    ∀ j f₀, RunConv p.s ω z ((p.γ j).1 f₀) := by
  have cusp := p.cusp_not_mem_zeroSlots v
  rw [hs] at cusp
  have coeffs := (Route.field_test p.M p.U p.r).choose_spec φ cover p.γ
  unfold InputsOver at inputs
  rw [hs] at inputs
  rw [hs]
  refine LocalSplitting.common_at_wire E δ hd hσ hκ hz hδ f hf p.lit φ C B n
    hC T hT (p.zeroSlots v) cusp ?_ ?_ coeffs inputs
  · intro o ho j hj
    have zero := (Finset.mem_filter.mp hj).2.2 o ho
    rw [hv, hs] at zero
    exact zero
  · intro j
    have price : zeroOn (p.zeroSlots v)
        (p.v.s.press φ (Arith.Emb.ofCompleted v (ω.comp φ))) j < r j / 2 := paid j
    have rate : p.v.s = newRate I p.w C B n := by
      rw [hv]
      rfl
    rw [rate] at price
    by_cases hj : j ∈ p.zeroSlots v
    · simpa only [zeroOn, if_pos hj] using price
    · simpa only [zeroOn, if_neg hj] using price

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
end
