import SectionConjecture.LogBound.PlaneAnchor.FormMinor

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

/-- Relations on the monomials follow from the three partials in the
order x, y, z used to build the square minor. -/
theorem minor_relations {d : ℕ} (hd : 3 ≤ d) (F : MvPolynomial (Fin 3) ℂ) (b c e : ℂ)
    (hx : pderiv 2 F = C (d : ℂ) * (X 2 ^ (d - 1) - C b * X 1 ^ (d - 1)))
    (hy : pderiv 0 F = C (d : ℂ) * (X 0 ^ (d - 1) - C b * X 1 ^ (d - 1)))
    (hz : pderiv 1 F = C (d : ℂ) * (C e * X 1 ^ (d - 1) -
      C c * (X 2 + X 0) * X 1 ^ (d - 1 - 1)))
    (L : MvPolynomial (Fin 3) ℂ →ₗ[ℂ] ℂ)
    (hL : ∀ m : Terms (bound d), L (column d F m) = 0) :
    let k := d - 1
    let N := bound d
    let u := fun i j : ℕ => L (X 2 ^ i * X 0 ^ j * X 1 ^ (N - (i + j)))
    (∀ i j, i + k + j ≤ N → u (i + k) j = b * u i j) ∧
    (∀ i j, i < k → i + (j + k) ≤ N → u i (j + k) = b * u i j) ∧
    (∀ i j, i < k → j < k → e * u i j = c * (u (i + 1) j + u i (j + 1))) := by
  intro k N u
  clear_value (hu : u = _) (hN : N = _) (hk : k = _)
  have hk2 : 2 ≤ k := by omega
  have hN' : N = 3 * k - 2 := by rw [hN, bound]; omega
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  -- The column at `r + single p k` with pivot `p` is the monomial of `r` times `pderiv p F`.
  have col : ∀ (p : Fin 3) (i j l : ℕ), i + j + l + k = N →
      pivot d (Finsupp.single 2 i + Finsupp.single 0 j + Finsupp.single 1 l +
        Finsupp.single p k) = p →
      L (X 2 ^ i * X 0 ^ j * X 1 ^ l * pderiv p F) = 0 := by
    intro p i j l hdeg hp
    have hm : (Finsupp.single 2 i + Finsupp.single 0 j + Finsupp.single 1 l +
        Finsupp.single p k).degree = bound d := by
      rw [← hN]
      simpa only [map_add, Finsupp.degree_single] using hdeg
    have h := hL ⟨_, hm⟩
    simp only [column] at h
    rw [hp, ← hk, add_tsub_cancel_right] at h
    simpa only [X_pow_eq_monomial, monomial_mul_monomial, mul_one] using h
  rw [← hk] at hx hy hz
  simp only [hu]
  refine ⟨fun i j hij => ?_, fun i j hi hij => ?_, fun i j hi hj => ?_⟩
  · have h := col 2 i j (N - (i + k + j)) (by omega) (by simp [pivot, ← hk])
    have hexp : (X 2 ^ i * X 0 ^ j * X 1 ^ (N - (i + k + j)) *
        (C (d : ℂ) * (X 2 ^ k - C b * X 1 ^ k)) : MvPolynomial (Fin 3) ℂ) =
        (d : ℂ) • (X 2 ^ (i + k) * X 0 ^ j * X 1 ^ (N - (i + k + j)) -
          b • (X 2 ^ i * X 0 ^ j * X 1 ^ (N - (i + k + j) + k))) := by
      simp only [smul_eq_C_mul]
      ring
    rw [hx, hexp] at h
    simp only [map_smul, map_sub, smul_eq_mul] at h
    rw [show N - (i + j) = N - (i + k + j) + k by omega]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd0)
  · have h := col 0 i j (N - (i + (j + k))) (by omega)
      (by simp [pivot, ← hk, show ¬k ≤ i by omega])
    have hexp : (X 2 ^ i * X 0 ^ j * X 1 ^ (N - (i + (j + k))) *
        (C (d : ℂ) * (X 0 ^ k - C b * X 1 ^ k)) : MvPolynomial (Fin 3) ℂ) =
        (d : ℂ) • (X 2 ^ i * X 0 ^ (j + k) * X 1 ^ (N - (i + (j + k))) -
          b • (X 2 ^ i * X 0 ^ j * X 1 ^ (N - (i + (j + k)) + k))) := by
      simp only [smul_eq_C_mul]
      ring
    rw [hy, hexp] at h
    simp only [map_smul, map_sub, smul_eq_mul] at h
    rw [show N - (i + j) = N - (i + (j + k)) + k by omega]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd0)
  · obtain ⟨l, hl⟩ : ∃ l, N - (i + j) = l + k := ⟨N - (i + j) - k, by omega⟩
    have h := col 1 i j l (by omega)
      (by simp [pivot, ← hk, show ¬k ≤ i by omega, show ¬k ≤ j by omega])
    have hexp : (X 2 ^ i * X 0 ^ j * X 1 ^ l *
        (C (d : ℂ) * (C e * X 1 ^ k - C c * (X 2 + X 0) * X 1 ^ (k - 1))) :
        MvPolynomial (Fin 3) ℂ) =
        (d : ℂ) • (e • (X 2 ^ i * X 0 ^ j * X 1 ^ (l + k)) -
          c • (X 2 ^ (i + 1) * X 0 ^ j * X 1 ^ (l + (k - 1)) +
            X 2 ^ i * X 0 ^ (j + 1) * X 1 ^ (l + (k - 1)))) := by
      simp only [smul_eq_C_mul]
      ring
    rw [hz, hexp] at h
    simp only [map_smul, map_sub, map_add, smul_eq_mul] at h
    rw [hl, show N - (i + 1 + j) = l + (k - 1) by omega,
      show N - (i + (j + 1)) = l + (k - 1) by omega]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd0)

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
