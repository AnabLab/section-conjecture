import SectionConjecture.LogBound.TateSeeds.CuspPath
import SectionConjecture.LogBound.SeedEstimates.CuspLifts

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open DiagramBounds FourierGates MarkedCharts VolumeComparison Puiseux
open MovingGates MovingGates.Vertical Adapter BoundaryCosts.Physical

/-- The first vertex at the private cusp angle uses the root order
of the chart, even when the pool also serves other routes. -/
theorem first_radius {X : Type} (v : CuspRoute X)
    (start : v.r.centre 0 = v.S.c) (arc : v.r.arc 0 = Polynomial.X)
    (P : Pool) (order : P.e = v.M.e) (S : Bool → ℝ) (σ : qbar →+* ℂ) (θ : Circle)
    (wet : ∀ j f, Absolute σ (P.tint S (pair 1 θ) ∘ cuspSlot) (v.fibre j f)) :
    let δ := evalMarkings σ (P.tint S (pair 1 θ) ∘ cuspSlot) wet 0
    δ (Jet.coord v.S.C v.M.F) =
      δ (Jet.origin v.S.C v.M.F v.S.c) +
        (Real.exp (-S false) : ℂ) / ((rootHalo P.e).turn θ : ℂ) := by
  let s := TateSeeds.fibre v.U
  let i := pin (rootOrders v.M v.U) none 1
  have kept : (none : v.U.Var) ∉ s.moved := by
    simp [s]
  have zero_moved (j : v.U.Var) (hj : j ∈ s.moved) : i j = 0 := by
    have ne : j ≠ none := fun h => kept (h ▸ hj)
    simp [i, pin, ne]
  have exponent : s.rename i () = (v.M.e.val : ℤ) := by
    change s.rename i (s.ι none) = _
    rw [s.rename_ι kept]
    simp [i, pin, rootOrders]
  have first_mark :
      v.fibre 0 (Jet.coord v.S.C v.M.F) =
        v.fibre 0 (Jet.origin v.S.C v.M.F v.S.c) + HahnSeries.single (s.rename i) 1 := by
    change s.run ((v.γ 0).1 (algebraMap v.S.C.B v.M.F.A v.S.C.w)) =
      s.run ((v.γ 0).1 (algebraMap v.S.C.B v.M.F.A
        (algebraMap v.S.A v.S.C.B v.S.c))) + _
    rw [(v.γ 0).2.line, (v.γ 0).2.base, vertexLine, start, arc, Polynomial.eval₂_X,
      zRoot_pow_eq, pinJ_none_eq, s.run_add, s.run_single_kept zero_moved]
  have nonneg (j : Unit) : 0 ≤ s.rename i j := by
    cases j
    rw [exponent]
    exact Int.natCast_nonneg _
  dsimp only
  rw [evalMarkings_apply, evalMarkings_apply, first_mark,
    eval_add (wet 0 _) (absolute_single _ fun j _ => nonneg j), eval_single, map_one, one_mul]
  congr 1
  rw [mon, Fintype.prod_unique]
  change (vertical P.e S θ) ^ (s.rename i ()) = _
  rw [exponent, zpow_natCast, ← order, vertical_pow]

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
