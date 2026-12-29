import SectionConjecture.Phase2.OuterNorm.LiftCoprime
import SectionConjecture.Phase2.OuterNorm.LiftedSolution

/-!
# Recovering the outer norm on the generic fibre

Use the fixed degree bounds to pass from the divided system to the norm
identity. Coprimality in the residue field and full degree of the first
factor imply coprimality over the field of constants.
-/

namespace SectionConjecture.Phase2.OuterNorm.Unknowns

open Polynomial

variable {A k L : Type*} [CommRing A] [Field k] [Field L] {q d n ℓ : ℕ}
  {u a b : A} {D : A[X]} {s : Parameters k d} {f : Unknowns A}

/-- The same coefficient bounds hold after specialization. -/
theorem Bounded.map (hf : f.Bounded n d) (ψ : A →+* L) :
    (f.map ψ).Bounded n d :=
  ⟨natDegree_map_le.trans hf.degP, natDegree_map_le.trans hf.degB,
    natDegree_map_le.trans hf.degH, natDegree_map_le.trans hf.degE,
    natDegree_map_le.trans hf.degC⟩

/-- A solution of the lifted equations gives the required polynomials
with their bounds, norm, and first-order information at a. -/
theorem generic_solution (φ : A →+* k) (ψ : A →+* L) (hψ : Function.Injective ψ)
    (hq : 2 < q) (hd : 0 < d) (hn : n = q - 2 + q * d)
    (hu : φ u = 0) (ha : s.a = φ a) (hb : s.b = φ b) (hD : D.natDegree = d)
    (hfac : (X - C a) * (X - C b) * D = 1 + X ^ ℓ)
    (h : s.Initial q n (f.map φ)) (hf : f.Bounded n d)
    (hz : (f.map ψ).Vanishes q n (ψ u) (ψ a) (ψ b) (D.map ψ)) :
    ∃ P B : A[X], ∃ H : L[X],
      let P' := P.map ψ
      let B' := B.map ψ
      P' * (P' + (1 + X ^ ℓ) * B') + C (ψ u ^ q) * X ^ ℓ * B' ^ 2 = H ^ q ∧
        IsCoprime P' B' ∧ (P' + (P' + (1 + X ^ ℓ) * B')).natDegree ≤ (d + 1) * q ∧
        H.natDegree = 2 * (d + 1) ∧ H ≠ 0 ∧ (∃ e : A, P.eval a = u ^ (q - 1) * e) ∧
        φ (P.derivative.eval a) = 0 ∧ φ (B.eval a) ≠ 0 := by
  let J := (X - C a) * (X - C b)
  let P := f.P q u J
  let H := f.H u J
  obtain ⟨hp, hdeg, hp0, hc, hh, hval, hlin, hunit⟩ := reduction_data φ hq hd hu ha hb h hf
  have hab : ψ a ≠ ψ b :=
    hψ.ne fun he ↦ h.sample.distinct (ha.trans ((congrArg φ he).trans hb.symm))
  have hD' : (D.map ψ).natDegree = d := (natDegree_map_eq_of_injective hψ D).trans hD
  have hj : J.map ψ = (X - C (ψ a)) * (X - C (ψ b)) := by simp [J]
  have hL : J.map ψ * D.map ψ = 1 + X ^ ℓ := by rw [← Polynomial.map_mul, hfac]; simp
  have hn' : n + 2 = (d + 1) * q := by rw [add_mul, one_mul, Nat.mul_comm d]; omega
  have he := hz.norm (hf.map ψ) hq hn hab hD'
  rw [← hj, ← map_normEq, normEq, U] at he
  have hh' : (H.map ψ).natDegree = 2 * (d + 1) :=
    (natDegree_map_eq_of_injective hψ H).trans hh
  refine ⟨P, f.B, H.map ψ, ?_, isCoprime_map_of_isCoprime_map φ ψ hψ hdeg hp0 hc,
    ?_, hh', ?_, hval, hlin, hunit⟩
  · change (P * (P + J * D * f.B) + C (u ^ q) * ((J * D - 1) * f.B ^ 2) -
      H ^ q).map ψ = 0 at he
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_one, _root_.map_pow, hL, add_sub_cancel_left,
      sub_eq_zero] at he
    rw [mul_assoc (C _), _root_.map_pow]
    exact he
  · have hj' : (J.map ψ).natDegree ≤ 2 := by
      rw [hj]
      exact natDegree_mul_le_of_le (natDegree_X_sub_C_le _) (natDegree_X_sub_C_le _)
    have hdn : d ≤ n := (Nat.le_mul_of_pos_left d (show 0 < q by omega)).trans (by omega)
    rw [← hn', ← hL]
    have hp' : (P.map ψ).natDegree ≤ n + 2 := natDegree_map_le.trans hp.le
    exact natDegree_add_le_of_degree_le hp' (natDegree_add_le_of_degree_le hp'
      ((natDegree_mul_le_of_le (natDegree_mul_le_of_le hj' hD'.le)
        (show (f.B.map ψ).natDegree ≤ n - d from natDegree_map_le.trans hf.degB)).trans
          (by omega)))
  · intro h0
    rw [h0, natDegree_zero] at hh'
    omega

end SectionConjecture.Phase2.OuterNorm.Unknowns
