import SectionConjecture.LogBound.Kummer.FieldIndex
import SectionConjecture.LogBound.Kummer.IndexPower
import SectionConjecture.LogBound.Kummer

/-!
# Fixed losses in Proposition 12.1 (`prop:two`)

Passing from the projected point to a fixed multiple, and adjoining the
fixed coefficients required to define the charts, costs a constant
number of binary digits in the translation bound of Proposition 11.1.
The extension of coefficients need not be normal.
-/

open IntermediateField SAV

namespace SectionConjecture.LogBound.TranslationFloor

noncomputable section

open Kummer

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra F ℂ_[p]]
  {A : AbVar F} {P : A.Point ℂ_[p]} {L : IntermediateField F ℂ_[p]} {s : ℕ}

/-- A translation by a fixed vector iterates additively. -/
private theorem iterate {V : Type} [AddCommGroup V] (g : AddMonoid.End V)
    {x y : V} (hx : g x = x + y) (hy : g y = y) (m : ℕ) :
    (g ^ m) x = x + m • y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change g ((g ^ m) x) = _
    rw [ih, map_add, hx, map_nsmul,
      hy, succ_nsmul, add_assoc, add_comm y]

/-- The same index loss works for every level, division and torsion
vector, including divisions outside the image of multiplication by M
on the chosen division torsor. -/
theorem enlarge [CharZero F] (h : TranslationFloor A L P s)
    (E : IntermediateField F ℂ_[p]) [FiniteDimensional F E] {M c : ℕ}
    (hM : 0 < M) (hc : Module.finrank F E * M ≤ 2 ^ c) :
    TranslationFloor A (E ⊔ L) (M • P) (s + c) := by
  intro n
  obtain ⟨⟨Q, hQ⟩, tr⟩ := h n
  refine ⟨⟨M • Q, by rw [smul_comm, hQ]⟩, ?_⟩
  intro R τ hR hτ
  obtain ⟨σ, hL, hfix, hσ⟩ := tr Q τ hQ hτ
  obtain ⟨d, hd, hdeg, hE⟩ := power_fix E σ
  obtain ⟨k, r, hk⟩ := Square.exponent (Nat.mul_pos hd hM)
    ((Nat.mul_le_mul_right M hdeg).trans hc) n
  have hEL : σ ^ d ∈ (E ⊔ L).fixingSubgroup := by
    rw [fixingSubgroup_sup]
    exact ⟨(E.mem_fixingSubgroup_iff _).mpr hE,
      L.fixingSubgroup.pow_mem ((L.mem_fixingSubgroup_iff _).mpr hL) d⟩
  refine ⟨σ ^ (d * k), ?_, ?_, ?_⟩
  · rw [pow_mul]
    exact ((E ⊔ L).mem_fixingSubgroup_iff _).mp
      ((E ⊔ L).fixingSubgroup.pow_mem hEL k)
  · intro l S hS
    change absolute A (σ ^ (d * k)) S = S
    have he : absolute A σ S = S + 0 := by rw [add_zero]; exact hfix l S hS
    rw [map_pow, iterate _ he (map_zero _), smul_zero, add_zero]
  · have hz : (2 ^ n : ℕ) • (R - M • Q) = 0 := by
      rw [smul_sub, hR, smul_comm _ M, hQ, sub_self]
    have he := hfix n _ hz
    rw [map_sub, map_nsmul, hσ, smul_add] at he
    have hr : absolute A σ R = R + M • (2 ^ s : ℕ) • τ := by
      change A.map σ.toAlgHom R = _
      rw [sub_eq_iff_eq_add.mp he]
      abel
    have hf : absolute A σ (M • (2 ^ s : ℕ) • τ) = M • (2 ^ s : ℕ) • τ := by
      change A.map σ.toAlgHom _ = _
      rw [map_nsmul, map_nsmul, hfix n _ hτ]
    change absolute A (σ ^ (d * k)) R = _
    rw [map_pow, iterate _ hr hf, ← mul_smul, mul_right_comm d k M, hk,
      add_smul, pow_add, mul_smul, smul_comm _ (2 ^ s : ℕ),
      smul_comm (2 ^ n : ℕ) r, smul_comm (2 ^ n : ℕ), hτ,
      smul_zero, smul_zero, add_zero, mul_smul]

end
end SectionConjecture.LogBound.TranslationFloor
