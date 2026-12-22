import SectionConjecture.LogBound.Kummer.Tate
import SectionConjecture.LogBound.Kummer.PrimitiveRow

/-!
# Stable subgroups and detected rows, Proposition 11.1 (`prop:kummer2`)

The level n+1 preimage of the translation group at level n works
uniformly, including n = 0. The row comes from a missing point of
order two, so the trace of the integral operator is a unit.
-/

open Module

namespace SectionConjecture.LogBound.Kummer

noncomputable section

variable {Γ M : Type} [Group Γ] [AddCommGroup M]
  {ρ : Γ →* AddMonoid.End M} {P Q : M} {n : ℕ}

lemma orbit_stable (hp : ∀ g, ρ g P = P) (hQ : (2 ^ n : ℕ) • Q = P)
    (g : Γ) {x : M} (hx : x ∈ orbit ρ n Q) : ρ g x ∈ orbit ρ n Q := by
  obtain ⟨hx, h, hh, he⟩ := hx
  refine ⟨by rw [← map_nsmul, hx, map_zero], g * (h * g⁻¹), ?_, ?_⟩
  · intro l y hy
    rw [act_mul, act_mul, hh l _ (by rw [← map_nsmul, hy, map_zero]),
      ← act_mul, mul_inv_cancel, act_one]
  · have hd : (2 ^ n : ℕ) • (ρ g⁻¹ Q - Q) = 0 := by
      rw [smul_sub, ← map_nsmul, hQ, hp, sub_self]
    have hz := hh n _ hd
    rw [map_sub, he] at hz
    have he' : ρ h (ρ g⁻¹ Q) = ρ g⁻¹ Q + x := by
      rw [sub_eq_iff_eq_add.mp hz]
      abel
    rw [act_mul, act_mul, he', map_add, ← act_mul, mul_inv_cancel, act_one]

namespace Two

theorem preimage_stable (hp : ∀ g, ρ g P = P) (hQ : (2 ^ n : ℕ) • Q = P)
    (g : Γ) (l : ℕ) (w : T M) (hw : w ∈ preimage (orbit ρ n Q) l) :
    rep ρ g w ∈ preimage (orbit ρ n Q) l :=
  orbit_stable hp hQ g (x := level l w) hw

theorem detected_row [Module.Free ℤ_[2] (T M)] [Module.Finite ℤ_[2] (T M)]
    (h : Full M) (hd : Detector ρ n Q) :
    ∃ X : Module.End ℤ_[2] (T M), LinearMap.trace ℤ_[2] (T M) X = 1 ∧
      ∀ w ∈ preimage (orbit ρ n Q) (n + 1), ∃ y : T M, X w = (2 ^ (n + 1) : ℕ) • y := by
  obtain ⟨χ, ⟨v, hv, hχ⟩, hk⟩ := hd
  obtain ⟨x, hx⟩ := h 1 v (by simpa using hv)
  apply primitive_row _ (x := x)
  intro hx'
  apply hχ
  rw [← hx, to_first x n, ← map_nsmul]
  exact hk _ hx'

end Two
end
end SectionConjecture.LogBound.Kummer
