import SectionConjecture.LogBound.IntegralGerms.Roots

/-!
# Both scalar factors in the finite frame

For the frame formula in [S], lines 9552–9590, and Lemma 21.5
(`lem:fixD`), handle separately the translation of the logarithm and the
radical on each sheet. All powers used by the two directions of transport
have integral coefficients.
-/

namespace SectionConjecture.LogBound.IntegralGerms

noncomputable section

open PowerSeries
open OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals

variable {N : ℕ} [NeZero N] {v : AbsoluteValue ℂ ℝ} (hv : IsNonarchimedean v)
  (hN : v N = 1)

/-- Coefficient bound for a root of the frame argument and all signed powers. -/
def Controlled (w : ℂ⟦X⟧ˣ) : Prop :=
  ∀ j : ℤ, (w ^ j).val ∈ integral hv

/-- Checking the two directions suffices. -/
theorem controlled_of_inv (w : ℂ⟦X⟧ˣ) (h : w.val ∈ integral hv)
    (hi : (w⁻¹).val ∈ integral hv) : Controlled hv w := by
  intro j
  cases j with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact (integral hv).pow_mem h n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact (integral hv).pow_mem hi (n+1)

/-- The Taylor expansion of the root of a degree d monomial in the
moving coordinate divided by its marked constant. -/
def normalized (N d : ℕ) := PowerSeries.binomialSeries ℂ ((d : ℚ) / N)

/-- Its constant coefficient is one. -/
theorem normalized_zero (N d : ℕ) : constantCoeff (normalized N d) = 1 := by
  simp [normalized]

/-- Raising to the level recovers the original monomial. -/
theorem normalized_pow (d : ℕ) : normalized N d ^ N = (1 + X) ^ d := by
  unfold normalized
  rw [binomialSeries_pow, div_mul_cancel₀ _ (by exact_mod_cast NeZero.ne N),
    binomialSeries_nat]

include hN

/-- Integral coefficients of the monomial root. -/
theorem normalized_mem (d : ℕ) : normalized N d ∈ integral hv := by
  simpa [normalized] using binomial hv hN (d : ℤ)

/-- The root chosen at the endpoint specifies the translation factor
with its inverse in the integral series ring. -/
theorem translation {a ξ : ℂ} (ha : v a = 1) (hξ : ξ ^ N = a) :
    ∃ w : ℂ⟦X⟧ˣ, constantCoeff w.val = ξ ∧
      w.val ^ N = C a * (1 + X) ∧ Controlled hv w := by
  have hξv : v ξ = 1 := by
    apply (pow_left_inj₀ (v.nonneg _) zero_le_one (NeZero.ne N)).mp
    rw [← map_pow, hξ, ha, one_pow]
  have hξ0 : ξ ≠ 0 := by
    intro e
    simp [e] at hξv
  let f := C ξ * normalized N 1
  let g := C ξ⁻¹ * PowerSeries.binomialSeries ℂ (((-1 : ℤ) : ℚ) / N)
  have hg : f * g = 1 := by
    unfold f g normalized
    rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ hξ0, map_one, one_mul,
      ← binomialSeries_add, ← add_div]
    simp
  let w : ℂ⟦X⟧ˣ := ⟨f,g,hg,(mul_comm _ _).trans hg⟩
  refine ⟨w, ?_, ?_, controlled_of_inv hv w ?_ ?_⟩
  · change constantCoeff (C ξ * normalized N 1) = ξ
    rw [map_mul, constantCoeff_C, normalized_zero, mul_one]
  · change (C ξ * normalized N 1) ^ N = _
    rw [mul_pow, ← map_pow, hξ, normalized_pow, pow_one]
  · exact (integral hv).mul_mem (constant hv hξv.le) (normalized_mem hv hN 1)
  · exact (integral hv).mul_mem (constant hv (a := ξ⁻¹) (by rw [map_inv₀, hξv, inv_one]))
      (binomial hv hN (-1))

/-- A single shear factor. Select this sheet by taking exponent zero
on all the other sheets of the joint frame. -/
theorem sheet {ζ z : ℂ} {t : ℂ⟦X⟧} (hζ : v ζ = 1) (hz : v z < 1)
    (ht : constantCoeff t = 1) (hi : t ∈ integral hv)
    (s : Sheets v N ζ z t) (b : ZMod N) : Controlled hv (s.w b) := by
  intro j
  have h := s.product hv hN hζ hz ht hi (fun i => if i = b then j else 0)
  rw [Finset.prod_eq_single b] at h
  · simpa using h
  · intro i _ he
    simp [he]
  · simp

/-- At a small monomial value m and a chosen root z, the argument has
the asserted strict coefficient bound. All sheet units exist for this
one z and are controlled in both directions. -/
theorem monomial {ζ m z : ℂ} (hζ : IsPrimitiveRoot ζ N) (hm : v m < 1)
    (hz : z ^ N = m) (d : ℕ) :
    v z < 1 ∧ (∀ i, v (coeff i (C z * normalized N d)) ≤ v z) ∧
      ∃ s : Sheets v N ζ z (normalized N d), ∀ b, Controlled hv (s.w b) := by
  have h : v z < 1 := by
    by_contra! he
    have hle := one_le_pow₀ he (n := N)
    rw [← map_pow, hz] at hle
    exact hm.not_ge hle
  have ht := normalized_zero N d
  have hi := normalized_mem hv hN d
  have hu := abs_primitive hζ v
  obtain ⟨s⟩ := Sheets.exists_sheets hv hN hu h ht
  refine ⟨h, fun i => ?_, s, sheet hv hN hu h ht hi s⟩
  rw [coeff_C_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) (bound hv hi i)

end
end SectionConjecture.LogBound.IntegralGerms
