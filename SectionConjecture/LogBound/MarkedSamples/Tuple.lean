import SectionConjecture.LogBound.MarkedSamples.Open

/-!
# The height open for the original approximation sequence

Section 11 and Proposition 12.1(3). Both the scale and the polynomial
degree in this proof are those of the family used to choose the packet.
-/

open Filter MvPolynomial
open OAI.NumberTheory.Transcendence.Arith
open Elim

namespace SectionConjecture.LogBound.Approximation.Centres

noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {x : ι → ℂ_[p]} (s : Centres x)

/-- The whole height loss from projection to the parameters is subpower. -/
theorem height_loss {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Branches.cost (Fin s.m) ι (((p ^ s.b : ℕ) : ℚ)⁻¹) *
      s.family.H n ≤ (s.scale n : ℝ) ^ ε := by
  let C := Branches.cost (Fin s.m) ι (((p ^ s.b : ℕ) : ℚ)⁻¹)
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp s.scales
  filter_upwards [s.family.subpower (ε / 2 / 2) (by positivity),
    s.scales.eventually_ge_atTop 2,
    ((tendsto_rpow_atTop (half_pos hε)).comp ht).eventually_ge_atTop C] with n hn hs hc
  have hk : (s.family.k n : ℝ) ≤ (s.scale n : ℝ) ^ 2 := by
    have h : s.family.k n ≤ s.scale n ^ 2 := by
      rw [sq]
      exact (lt_twice_dyadic _).le.trans (Nat.mul_le_mul_right _ hs)
    exact_mod_cast h
  have hb := hn.trans (Real.rpow_le_rpow (by positivity) hk (by positivity))
  rw [← Real.rpow_natCast_mul (by positivity), Nat.cast_ofNat,
    mul_div_cancel₀ _ (by norm_num)] at hb
  change C ≤ (s.scale n : ℝ) ^ (ε / 2) at hc
  have h := mul_le_mul hc hb (Nat.cast_nonneg _) (by positivity)
  rwa [← Real.rpow_add_of_nonneg (by positivity) (half_pos hε).le (half_pos hε).le,
    add_halves] at h

/-- Take any ring-valued presentation of the same affine graph. -/
theorem height_at {T : Type} [CommRing T] [IsDomain T]
    (e : T →ₐ[ℤ] ℂ_[p]) (he : Function.Injective e)
    (n : ℕ) (a : Fin s.m → T) (v : ι → T)
    (ha : e ∘ a = s.base) (hv : e ∘ v = s.point n) :
    ∃ b : T, b ≠ 0 ∧ ∀ {L : Type} [Field L] [NumberField L] (u : T →ₐ[ℤ] L),
      u b ≠ 0 → 1 + affineHeight (u ∘ v) ≤
        Branches.cost (Fin s.m) ι (((p ^ s.b : ℕ) : ℚ)⁻¹) * s.family.H n *
          (1 + affineHeight (u ∘ a)) := by
  apply Branches.height_open e he (x := a) (w := v)
    (pow_pos (Fact.out : p.Prime).pos s.b) (Nat.one_le_cast.mpr (s.family.hH n))
  intro i
  obtain ⟨P, hP, hc, _, hr, hd⟩ := (s.family.sheet n).root (some i)
  have hn : atTuple s.base P ≠ 0 := by
    intro hz
    change _ ≤ ‖(atTuple s.base P).derivative.eval _‖ at hd
    rw [hz, Polynomial.derivative_zero, Polynomial.eval_zero, norm_zero] at hd
    exact (Real.exp_pos _).not_ge hd
  refine ⟨P, ⟨Nat.cast_le.mpr hP, hc⟩, ?_⟩
  rw [ha, map_mul, map_natCast, Nat.cast_pow, ← Function.comp_apply (f := e), hv,
    point, recover, mul_div_cancel₀ _ (factor_ne p s.b)]
  exact ⟨hn, hr⟩

end
end SectionConjecture.LogBound.Approximation.Centres
