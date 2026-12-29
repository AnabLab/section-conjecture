import SectionConjecture.LogBound.MovingGates.Vertical.Mild
import SectionConjecture.LogBound.MovingGates.Vertical.Deck
import SectionConjecture.LogBound.MovingGates.Vertical.Pole
import SectionConjecture.LogBound.MovingGates.Vertical.Analytic

/-!
# Continuation at the two moving ends of a marked path

In trcal 289–312 and [M] 8121–8227 the moving marking on a slice
lies over the line coordinate `c + B.cp / z` on a fixed complex fibre.
Combine the local sections, the common change of marking and the two
pole estimates before choosing the label strings and the mode count.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink.Transport Exterior MarkedCharts

variable {S : Bottom}

/-- Both ends satisfy the hypotheses for `sky_gate`. The cost per mode
depends only on the intermediate jet multiplier. The additive cost may
depend on the specialization of the framed chart, and is common to all
paths, mode counts, initial lifts and actions on the main register. -/
theorem exists_ends (P : MarkedChart S) (a : S.A →+* ℂ) (C₁ : ℕ) (hC₁ : 0 < C₁) :
    ∃ W : ℕ, ∀ {M E : Type} [Fintype M] [Fintype E] [DecidableEq M] [DecidableEq E]
      (σ : qbar →+* ℂ) (ρ : P.G →* Equiv.Perm (M × E)) (D : ℕ) {n : ℕ}
      (v : Fin (n + 1) → P.F.A →+* ℂ) (B : BlaschkeData) (c : ℂ),
      (∀ g, ∃ p : Equiv.Perm M, ρ g = p.prodCongr (.refl E)) →
      (∀ i, (v i).comp (Jet.origin S.C P.F) = a) →
      (∀ z ∈ B.field, z ≠ 0) →
      (∀ z ∈ B.field, ∀ i ∈ S.C.holes, c + B.cp / z ≠ a i) →
      Ends B (fibreLit P a c) (enterStep σ ρ D (C₁ * D) v)
        (leaveStep σ ρ D (C₁ * D) v) (100 * C₁ * D + W) := by
  obtain ⟨W, hw⟩ := exists_ends_poles P a C₁ hC₁
  refine ⟨W, ?_⟩
  intro M E _ _ _ _ σ ρ D n v B c hρ hv nz free
  exact {
    nz := nz
    localLift := localLift_fibreLit σ ρ D (C₁ * D) a c v nz free
    change z _ _ _ hx hy := end_steps_change σ ρ D (C₁ * D) v hρ a c (B.cp / z) hx hy
    poles := hw σ ρ D v B c hv (fun _ hu => eventually_field B hu)
      (fun u _ => mild_translate (S.C.map a) c u B.cp (nz B.cp B.cp_mem))
  }

end
end SectionConjecture.LogBound.MovingGates.Vertical
