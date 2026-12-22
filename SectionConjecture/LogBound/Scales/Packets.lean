import SectionConjecture.LogBound.Scales.Scaled

/-!
# Effective centre and packet estimates on the chosen subsequence

The height and hit estimates refer to the very same closed point. They
hold for every cover after ρ is fixed. The distance estimate here is at
the distinguished centre. Moving over a sheet also requires controlling
the analytic functions on it.
-/

open Filter SAV
open OAI.NumberTheory.Transcendence.Arith (affineHeight)

namespace SectionConjecture.LogBound

noncomputable section

variable {p : ℕ} [Fact p.Prime]

namespace Approximation.Centres

/-- Recover the coordinates before normalization with an arbitrarily
small loss in the exponent, simultaneously on the full finite tuple. -/
theorem near {ι : Type} [Fintype ι] {x : ι → ℂ_[p]} (s : Centres x)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop,
      dist (s.point j) x ≤ Real.exp (-((s.scale j : ℝ) ^ (1 - ε))) := by
  let N := ‖(p : ℂ_[p]) ^ s.b‖
  have hN : 0 < N := norm_pos_iff.mpr (factor_ne p s.b)
  have ht : Tendsto (fun j => (s.scale j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp s.scales
  filter_upwards [ht.eventually_gt_atTop 0, ht.eventually_ge_atTop (-(2 * Real.log N)),
    ((tendsto_rpow_atTop hε).comp ht).eventually_ge_atTop 2] with j hx hlog hpow
  let X : ℝ := s.scale j
  change 0 < X at hx
  change -(2 * Real.log N) ≤ X at hlog
  change 2 ≤ X ^ ε at hpow
  have hK : X ≤ s.family.k j := Nat.cast_le.mpr (dyadic_le (by have := s.family.k_large j; omega))
  have hsmall : X ^ (1 - ε) ≤ X / 2 := by
    rw [Real.rpow_sub hx, Real.rpow_one]
    exact div_le_div_of_nonneg_left hx.le (by norm_num) hpow
  have h : Real.exp (-(s.family.k j : ℝ)) / N ≤ Real.exp (-(X ^ (1 - ε))) := by
    rw [← Real.exp_log hN, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith)
  apply (dist_pi_le_iff (Real.exp_pos _).le).mpr
  intro i
  calc
    _ = dist (s.family.w j (some i)) (enlarged x s.b s.t (some i)) / N := by
      conv_lhs => rhs; rw [← recover_enlarged x s.b s.t]
      rw [point, recover, recover, dist_eq_norm, ← sub_div, norm_div, ← dist_eq_norm]
    _ ≤ _ := (div_le_div_of_nonneg_right (close s.family j (some i)) hN.le).trans h

end Approximation.Centres

namespace Counterexample.Coordinates.Prepared.Stages

open AV Inputs.SplitSheets

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {n : ℕ} {u : Fin n → PadicAlgCl p}
  {b : c.Prepared u} {f : b.Fixed} {C₁ : ℕ} (r : Stages f C₁)

/-- (11.1) for the distinguished centre, including the extra coordinates
of the logarithm on the vector extension. -/
theorem centre : ∀ᶠ i in atTop, dist (b.model.point (r.round.index i)) (c.input u) ≤
    Real.exp (-((r.round.k i : ℝ) ^ (1 + r.window.γ / 8))) := by
  have ht := r.round.asc.tendsto_atTop
  filter_upwards [ht.eventually (b.model.centres.near (div_pos r.window.gamma.1
    (by norm_num : (0 : ℝ) < 16))), ht.eventually (b.model.centres.scales.eventually_ge_atTop 1)]
    with i hi hK
  apply r.round.distance i hK
  apply (dist_pi_le_iff (Real.exp_pos _).le).mpr
  intro l
  exact ((dist_pi_le_iff (Real.exp_pos _).le).mp hi) (.inl l)

/-- §11.1 and (11.1) (`eq:scaledbounds`), in the form needed to charge
the height of the affine model in Proposition 12.1 (`prop:two`).
The point can avoid a prescribed closed set. All estimates on H refer
to this point. The denominator for hits is the degree over E. -/
theorem packets : ∀ᶠ i in atTop,
    let K : ℝ := b.model.centres.scale (r.round.index i)
    let k' : ℝ := r.round.k i
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2 < K ^ (1 - r.window.γ) * ρ ∧
      ∀ (E : Type) [Field E] [NumberField E] (C : Cover E b.model.centres.m),
        ∀ avoid : C.B, avoid ≠ 0 → ∃ t : C.Point, t.eval avoid ≠ 0 ∧
          1 + affineHeight t.base ≤ K ^ (1 - r.window.γ) * ρ ∧
          (∀ H : ℝ, 1 + H ≤ K ^ (r.window.γ / 8) * (1 + affineHeight t.base) →
            1 + H + Real.log k' ≤ ρ * k' ^ r.window.α) ∧
          ∀ (e : E →+* ℂ_[p]) (s : C.Sheet b.model.centres.base (Real.exp (-K)) e),
            r.c₀ * ρ / C.degree ≤ (Nat.card (t.hits s) : ℝ) / Module.finrank E t.D := by
  filter_upwards [r.round.height b.model.centres.scales] with i h
  obtain ⟨ρ, hρ, hu, hl, hg⟩ := (r.round.good i).2
  refine ⟨ρ, hρ, hu, hl, ?_⟩
  intro E _ _ C avoid ha
  obtain ⟨t, ht, hh, hs⟩ := hg E C avoid ha
  exact ⟨t, ht, hh, fun H hH => h ρ H hρ hl
    (hH.trans (mul_le_mul_of_nonneg_left hh (by positivity))), hs⟩

end Counterexample.Coordinates.Prepared.Stages
end
end SectionConjecture.LogBound
