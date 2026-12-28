import SectionConjecture.LogBound.TateSeeds.CuspPath
import SectionConjecture.LogBound.SeedEstimates.CuspLifts
import SectionConjecture.LogBound.MovingGates.ZeroArc

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open DiagramBounds FourierGates MarkedCharts VolumeComparison Puiseux
open MovingGates MovingGates.Vertical

/-- The base is common to all restricted sheets. A zero-arc sheet is
unchanged by varying the single remaining argument. -/
theorem fixed_evaluations {X : Type} (v : CuspRoute X) (σ : qbar →+* ℂ)
    (x y : Unit → ℂ) (hx : ∀ j f, Absolute σ x (v.fibre j f))
    (hy : ∀ j f, Absolute σ y (v.fibre j f)) (j : Fin (v.r.n + 1)) :
    (evalMarkings σ x hx j).comp (Jet.origin v.S.C v.M.F) =
      (evalMarkings σ y hy 0).comp (Jet.origin v.S.C v.M.F) ∧
    (v.r.arc j = 0 → evalMarkings σ x hx j = evalMarkings σ y hy j) := by
  -- After restricting to the fibre, every surviving exponent is read at the cusp.
  have fixed {f : Puiseux v.U.Var qbar} (hf : ∀ i ∈ f.support, i none = 0) :
      eval σ x ((TateSeeds.fibre v.U).run f) = eval σ y ((TateSeeds.fibre v.U).run f) := by
    apply tsum_congr
    intro i
    by_cases hi : i ∈ ((TateSeeds.fibre v.U).run f).support
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (HahnSeries.SummableFamily.support_hsum_subset hi)
      have hz : i () = 0 := by
        have h := ((TateSeeds.fibre v.U).mem_box ha).1 none (by simp)
        exact h.symm.trans (hf a ((TateSeeds.fibre v.U).support_term ha).1)
      apply congrArg ((σ (((TateSeeds.fibre v.U).run f).coeff i)) * ·)
      apply Finset.prod_congr rfl
      rintro ⟨⟩ _
      simp [hz]
    · rw [HahnSeries.mem_support, not_not] at hi
      simp only [term, hi, map_zero, zero_mul]
  constructor
  · apply RingHom.ext
    intro f
    let r := algebraMap v.S.C.B v.M.F.A (algebraMap v.S.A v.S.C.B f)
    change eval σ x ((TateSeeds.fibre v.U).run ((v.γ j).1 r)) =
      eval σ y ((TateSeeds.fibre v.U).run ((v.γ 0).1 r))
    unfold r
    rw [(v.γ j).2.base, (v.γ 0).2.base]
    exact fixed fun i hi => (baseSeries_support v.U v.M.q f i hi).2
  · intro hj
    have h : IsVertex v.M v.U (v.r.centre j) 0 (v.γ j).1 := by
      rw [← hj]
      exact (v.γ j).2
    exact RingHom.ext fun f => fixed (h.zero_arc_support f)

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
