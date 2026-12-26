import SectionConjecture.LogBound.MovingGates.LocalPrice
import SectionConjecture.LogBound.MovingGates.LocalRate
import SectionConjecture.LogBound.SeedEstimates.ArchSlice

/-!
# One tariff for all the moving bands

Trchoice 6–9 and 46–60. The cutoff in k depends only on the
uniform estimates and the least allowed depth exponent. Neither
the tariff coefficient nor the cutoff depends on η, the label
action, the angles, or the replica.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter Puiseux MarkedCharts MovingGates
open HodgeBounds.CompositeHeights (Airy)
open scoped Grid Alphabet Matrix.Norms.L2Operator

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (p : Wire L ℓ σ)

/-- Numerical estimates at the selected complex embedding, with
the unrooted variables I and the coefficients of the actual substitution. -/
structure Estimates (k D H c t M J : ℝ) (m : ℕ) where
  I : Type
  [fin : Fintype I]
  C : Airy qbar
  B : Airy qbar
  n : ℕ
  T : Option Nat.Primes → Finset p.A
  after : p.v = p.s.after I p.w C B n T
  degree : (n : ℝ) ≤ k ^ 2
  route : p.w.s (Transport.Port.arch σ) ≤ D
  cost : B (Transport.Port.arch σ) + C (Transport.Port.arch σ) +
    geo (fun _ : I => 1) (fun _ => 1) ≤ H * (1 + Real.log k) ^ m
  kept : ∀ i ∉ p.s.moved, D < p.W (p.s.ι i)
  positive : ∀ j ∈ T none, 0 < p.W j
  depth : ∀ j, (∀ i ∉ p.s.moved, p.s.ι i ≠ j) → j ∉ T none → c * k ^ t ≤ p.W j
  cusp : ℓ.S false ≤ M * k
  length : ((30 * p.r.n * (p.C + 1) : ℕ) : ℝ) ≤ J

attribute [instance] Estimates.fin

theorem tariff_le {k M J : ℝ} (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hs : p.v.s (Transport.Port.arch σ) ≤ k) (hc : ℓ.S false ≤ M * k)
    (hJ : ((30 * p.r.n * (p.C + 1) : ℕ) : ℝ) ≤ J) :
    p.tariff ≤ J * (1 + M) * k := by
  rw [tariff, mul_assoc J, add_mul, one_mul]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hs hc) (Nat.cast_nonneg _)) ?_
  exact mul_le_mul_of_nonneg_right hJ (by positivity)

/-- One choice of G, with the two-sided rates for every later η. -/
theorem uniform {D H c t M J : ℝ} (m : ℕ) (hm : 0 < m)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hc : 0 < c) (ht : 0 < t) (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ G ≥ (0 : ℝ), ∀ᶠ k : ℝ in atTop,
      ∀ {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
        (p : Wire L ℓ σ), p.Estimates k D H c t M J m →
        p.Room ∧ p.tariff ≤ G * k ∧ p.Wet ∧
        ∀ (a : ThermalData k) (η : ℝ), 0 < η → p.Rates a η (charge G η) := by
  refine ⟨J * (1 + M), by positivity, ?_⟩
  filter_upwards [LocalPrice.eventual_price m hm hD hH hc ht, eventually_gt_atTop 1] with k h hk
  intro L ℓ σ p e
  obtain ⟨hs, hr⟩ := h (I := e.I) p.s p.w e.C e.B e.n e.T σ e.degree e.route e.cost
  have hroom : p.Room := by
    unfold Room
    rw [e.after]
    exact hr p.W e.kept e.positive e.depth
  have hp := p.tariff_le (zero_lt_one.trans hk).le hM (by rw [e.after]; exact hs.le)
    e.cusp e.length
  exact ⟨hroom, hp, p.wet_of_room hroom, fun a η he =>
    p.rates_of_room a hroom hk he (by positivity) hp⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
