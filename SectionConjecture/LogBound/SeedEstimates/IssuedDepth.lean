import SectionConjecture.LogBound.SeedEstimates.LocalTariff

/-!
# Room and rates for the issued depths

Trchoice 6–9. The sampling and ramp depths are powers of the height,
the cusp and deep depths are linear, and the time depth is a fixed
multiple of another power. The exponents and coefficients can vary
above positive lower bounds. A reserved passive axis only needs
positive depth.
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

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}

/-- The substitution and coefficient estimates on one band, with the
actual depth choices, number of steps and jet multiplier. -/
structure Issued (p : Wire L ℓ σ) (k D H c t M : ℝ) (m n₀ C₀ : ℕ) where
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
  steps : p.r.n ≤ n₀
  jets : p.C ≤ C₀
  s : ℝ
  a : ℝ
  sampling : t ≤ s
  time : t ≤ a
  sample : ℓ.S true = k ^ s
  cusp : ∃ b ∈ Set.Icc c M, ℓ.S false = b * k
  kept : ∀ i ∉ p.s.moved, i = none ∨ i = some 0
  passive : ∀ j, j ≠ p.axis true → j ≠ p.axis false →
    p.W j = k ^ s ∨ (∃ b ≥ c, p.W j = b * k) ∨
      (∃ b ≥ c, p.W j = b * k ^ a) ∨ j ∈ T none ∧ 0 < p.W j

attribute [instance] Issued.fin

namespace Issued

variable {p : Wire L ℓ σ} {k D H c t M : ℝ} {m n₀ C₀ : ℕ}
  (e : p.Issued k D H c t M m n₀ C₀)

/-- All the unreserved depths dominate the same positive power.
The two active axes always satisfy this bound. -/
theorem depth (hk : 1 ≤ k) (hc : 0 < c) (j : p.A) :
    min c 1 * k ^ min t 1 ≤ p.W j ∨
      j ≠ p.axis true ∧ j ≠ p.axis false ∧ j ∈ e.T none ∧ 0 < p.W j := by
  have hk₀ : 0 ≤ k := zero_le_one.trans hk
  have hpow {b x : ℝ} (hb : min c 1 ≤ b) (hx : min t 1 ≤ x) :
      min c 1 * k ^ min t 1 ≤ b * k ^ x :=
    mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le hk hx) (by positivity)
      ((le_min hc.le zero_le_one).trans hb)
  have hramp : min c 1 * k ^ min t 1 ≤ k ^ e.s := by
    simpa only [one_mul] using hpow (min_le_right c 1) ((min_le_left t 1).trans e.sampling)
  have hlinear (b : ℝ) (hb : c ≤ b) : min c 1 * k ^ min t 1 ≤ b * k := by
    simpa only [Real.rpow_one] using hpow ((min_le_left c 1).trans hb) (min_le_right t 1)
  by_cases hs : j = p.axis true
  · rw [hs, p.scale, e.sample]
    exact Or.inl hramp
  by_cases hu : j = p.axis false
  · obtain ⟨b, hb, he⟩ := e.cusp
    rw [hu, p.scale, he]
    exact Or.inl (hlinear b hb.1)
  rcases e.passive j hs hu with h | ⟨b, hb, h⟩ | ⟨b, hb, h⟩ | h
  · exact Or.inl (hramp.trans_eq h.symm)
  · exact Or.inl ((hlinear b hb).trans_eq h.symm)
  · exact Or.inl ((hpow ((min_le_left c 1).trans hb)
      ((min_le_left t 1).trans e.time)).trans_eq h.symm)
  · exact Or.inr ⟨hs, hu, h⟩

/-- Once the common power dominates the route bound, all the
numerical hypotheses of the tariff estimate hold. -/
def estimates (hk : 1 ≤ k) (hD : 0 ≤ D) (hc : 0 < c)
    (hd : D < min c 1 * k ^ min t 1) :
    p.Estimates k D H (min c 1) (min t 1) M ((30 * n₀ * (C₀ + 1) : ℕ) : ℝ) m where
  I := e.I
  C := e.C
  B := e.B
  n := e.n
  T := e.T
  after := e.after
  degree := e.degree
  route := e.route
  cost := e.cost
  kept i hi := by
    rcases e.depth hk hc (p.s.ι i) with h | ⟨hs, hu, -⟩
    · exact hd.trans_le h
    · rcases e.kept i hi with rfl | rfl
      · exact absurd p.cusp.symm hu
      · exact absurd p.sample.symm hs
  positive j _ := (e.depth hk hc j).elim
    (fun h => (hD.trans_lt hd).trans_le h) (fun h => h.2.2.2)
  depth j _ hj := (e.depth hk hc j).resolve_right fun h => hj h.2.2.1
  cusp := by
    obtain ⟨b, hb, he⟩ := e.cusp
    rw [he]
    exact mul_le_mul_of_nonneg_right hb.2 (zero_le_one.trans hk)
  length := Nat.cast_le.mpr (Nat.mul_le_mul (Nat.mul_le_mul_left 30 e.steps)
    (Nat.add_le_add_right e.jets 1))

end Issued

/-- One tariff constant and one height cutoff before choosing the band,
depth exponents, route, label action, replica or angular parameters. -/
theorem uniform_issued {D H c t M : ℝ} (m n₀ C₀ : ℕ) (hm : 0 < m)
    (hD : 0 ≤ D) (hH : 0 ≤ H) (hc : 0 < c) (ht : 0 < t) (hM : 0 ≤ M) :
    ∃ G ≥ (0 : ℝ), ∀ᶠ k : ℝ in atTop,
      ∀ {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
        (p : Wire L ℓ σ), p.Issued k D H c t M m n₀ C₀ →
        p.Room ∧ p.tariff ≤ G * k ∧ p.Wet ∧
        ∀ (a : ThermalData k) (η : ℝ), 0 < η → p.Rates a η (charge G η) := by
  have hc' := lt_min hc one_pos
  have ht' := lt_min ht one_pos
  obtain ⟨G, hG, h⟩ := uniform m hm hD hH hc' ht' hM (Nat.cast_nonneg (30 * n₀ * (C₀ + 1)))
  refine ⟨G, hG, ?_⟩
  filter_upwards [h, LocalPrice.below_power 0 hD hc' ht', eventually_ge_atTop 1] with k hu hd hk
  simp only [pow_zero, mul_one] at hd
  exact fun p e => hu p (e.estimates hk hD hc hd)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
