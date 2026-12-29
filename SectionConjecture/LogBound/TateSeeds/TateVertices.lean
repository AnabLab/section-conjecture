import SectionConjecture.LogBound.TateSeeds.TateRadius
import SectionConjecture.LogBound.MarkedCharts.CuspRay

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open DiagramBounds FourierGates MarkedCharts VolumeComparison Puiseux
open MovingGates MovingGates.Vertical Adapter BoundaryCosts.Physical

/-- Identify the restricted tour with the marked base and its issued
interior stops. At the return the entire marking agrees. -/
theorem issued_vertices {X : Type} (v : CuspRoute X)
    (start : v.r.centre 0 = v.S.c) (arc : v.r.arc 0 = Polynomial.X)
    (mid : ∀ j, j ≠ 0 → j ≠ Fin.last v.r.n → v.r.arc j = 0)
    (loop : (v.γ (Fin.last v.r.n)).1 = (v.γ 0).1)
    (P : Pool) (order : P.e = v.M.e) (S : Bool → ℝ) (σ : qbar →+* ℂ) (θ : Circle)
    (wet : ∀ j f, Absolute σ (P.tint S (pair 1 θ) ∘ cuspSlot) (v.fibre j f)) :
    let a := σ.comp v.M.q
    let δ := evalMarkings σ (P.tint S (pair 1 θ) ∘ cuspSlot) wet
    let z := fun j => δ j (Jet.coord v.S.C v.M.F)
    (∀ j, (δ j).comp (Jet.origin v.S.C v.M.F) = a) ∧
      δ (Fin.last v.r.n) = δ 0 ∧
      dist (z 0) (a v.S.c) = Real.exp (-S false) ∧
      ∀ j, j ≠ 0 → j ≠ Fin.last v.r.n → z j = a (v.r.centre j) := by
  intro a δ z
  have base : ∀ j, (δ j).comp (Jet.origin v.S.C v.M.F) = a := by
    intro j
    ext x
    simp only [δ, a, RingHom.comp_apply, evalMarkings_apply, CuspRoute.fibre,
      substMarking_apply, Jet.origin, (v.γ j).2.base, TateSeeds.fibre_base, Puiseux.eval_C]
  refine ⟨base, ?_, ?_, ?_⟩
  · ext f
    simp only [δ, evalMarkings_apply, CuspRoute.fibre, substMarking_apply, loop]
  · have h := v.first_radius start arc P order S σ θ wet
    have h0 := RingHom.congr_fun (base 0) v.S.c
    simp only [RingHom.comp_apply] at h0
    simp only at h
    simp only [z, δ, a] at h0 ⊢
    rw [Complex.dist_eq, h, h0, add_sub_cancel_left, norm_div, Circle.norm_coe, div_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · intro j h0 hl
    simp only [z, δ, a, RingHom.comp_apply, evalMarkings_apply, CuspRoute.fibre,
      substMarking_apply, Jet.coord, (v.γ j).2.line, vertexLine, mid j h0 hl,
      Polynomial.eval₂_zero, add_zero, TateSeeds.fibre_base, Puiseux.eval_C]

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
