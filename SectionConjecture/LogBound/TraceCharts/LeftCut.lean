import SectionConjecture.LogBound.TraceCharts.TargetDomain
import SectionConjecture.LogBound.TraceCharts.LeftPeriod

/-!
# Étale parameters at common starts

Trperiod 981–1013. A lifted division point can lie far from the
origin of the left chart. Include one ground cut so the designated
slots are étale at every accepted point and every conjugate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV AV AlgebraicGeometry CategoryTheory Vertical Trace TraceRows PeriodBoxes
open Counterexample.Coordinates Projection.Geometry InverseChart
open OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {P : Projector G p} (T : OriginChart (target P)) {σ : Type} {u : σ → T.R}
  (ν : Parameters T.origin u)

/-- The same chart and the same ground cut work over all extensions,
before choosing the period coordinates or the trace depth. -/
theorem exists_left_cut :
    ∃ (f : T.R) (U : Cut P.A), T.origin f ≠ 0 ∧
      (algebraMap k (Localization.Away f)).FormalChart
        (algebraMap T.R (Localization.Away f) ∘ (u ∘ ν.index)) ∧
      ∀ [Algebra P.F ℂ] [Algebra k ℂ]
        (hincl : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ) (q : Origin P.A P.a)
        {ι : Type} [Fintype ι] (V : ι → Cut P.A) (i : ι), (V i).locus ≤ U.locus →
        ∀ (hg : 0 < P.a) (c : Coordinates P.A (2 * P.a)) (L : ℝ),
        ∀ z ∈ ((Cut.divisors q V hg).sections c).region.domain L,
          ∀ x : T.R →ₐ[k] ℂ, T.point x = pointAt hincl (targetCart P) q.lie z → x f ≠ 0 := by
  have := smooth T
  obtain ⟨f, hf, h⟩ := exists_formalChart (z := u ∘ ν.index) ν.basis ν.selected
  obtain ⟨U, hU⟩ := exists_target_domain P T f hf
  refine ⟨f, U, hf, h, ?_⟩
  intro _ _ hincl q ι _ V i hi hg c L z hz x hx
  obtain ⟨a, ha, hu⟩ := (hU (base_over hincl) q V i hi hg c L z hz).2
  have he : x = a := T.toChart.point_injective (hx.trans ha.symm)
  rw [he]
  exact hu

end SectionConjecture.LogBound.TraceCharts
