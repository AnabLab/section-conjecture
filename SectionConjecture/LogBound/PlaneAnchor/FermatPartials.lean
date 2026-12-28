import SectionConjecture.LogBound.PlaneAnchor.FormMinor

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open MvPolynomial

/-- The pure-power relations and the last partial in the Fermat deformation. -/
theorem deformation_partials {d : ℕ} (hd : 3 ≤ d) (a t : ℂ) :
    let k := d - 1
    let b := a ^ k
    let c := ((d : ℂ) - 1) * b
    let e := 2 * ((d : ℂ) - 1) * a ^ d - t
    let F := deformation d a t
    F.IsHomogeneous d ∧
    pderiv 2 F = C (d : ℂ) * (X 2 ^ k - C b * X 1 ^ k) ∧
    pderiv 0 F = C (d : ℂ) * (X 0 ^ k - C b * X 1 ^ k) ∧
    pderiv 1 F = C (d : ℂ) * (C e * X 1 ^ k - C c * (X 2 + X 0) * X 1 ^ (k - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
  intro k b c e F
  have hk : k = n + 1 := by simp [k]
  simp only [F, deformation]
  rw [show n + 2 - 1 = k from rfl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (X 2 + X 0 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
      (isHomogeneous_X ℂ 2).add (isHomogeneous_X ℂ 0)
    have h2 : (X 1 ^ k : MvPolynomial (Fin 3) ℂ).IsHomogeneous k := isHomogeneous_X_pow 1 k
    have h3 : (C ((((n + 2 : ℕ) : ℂ)) * a ^ k) * (X 2 + X 0) * X 1 ^ k :
        MvPolynomial (Fin 3) ℂ).IsHomogeneous (n + 2) := by
      have := ((h1.C_mul ((((n + 2 : ℕ) : ℂ)) * a ^ k)).mul h2)
      rwa [hk, show 1 + (n + 1) = n + 2 by omega] at this
    exact (((isHomogeneous_X_pow 2 (n + 2)).add (isHomogeneous_X_pow 0 (n + 2))).sub h3).add
      ((isHomogeneous_X_pow 1 (n + 2)).C_mul _)
  · simp only [b, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      pderiv_C, smul_eq_mul]
    rw [hk]
    simp [map_mul, map_natCast, map_ofNat]
    ring
  · simp only [b, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      pderiv_C, smul_eq_mul]
    rw [hk]
    simp [map_mul, map_natCast, map_ofNat]
    ring
  · simp only [c, e, b, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X,
      pderiv_C, smul_eq_mul]
    rw [hk]
    simp [map_mul, map_sub, map_natCast, map_ofNat]
    ring

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
