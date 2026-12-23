import SectionConjecture.LogBound.Equations.Jacobian

/-!
# Generators of a truncated algebra from first-order data

A subalgebra which surjects modulo the square of a nilpotent ideal
already equals the entire algebra. For Lemma 12.2 (`lem:equations`)
this transfers first-order elimination to all truncated jets.
-/

namespace SectionConjecture.LogBound.Equations.Jet
noncomputable section

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] {σ : Type}

variable (B : Subalgebra k A) (I : Ideal A)

/-- Approximate the nth layer modulo the next layer. -/
theorem layer (h : ∀ x : A, ∃ y ∈ B, x - y ∈ I ^ 2) (n : ℕ) :
    ∀ x ∈ I ^ n, ∃ y ∈ B, x - y ∈ I ^ (n + 1) := by
  induction n with
  | zero =>
    intro x _
    obtain ⟨y, hy, he⟩ := h x
    exact ⟨y, hy, Ideal.pow_le_pow_right (by decide : 0 + 1 ≤ 2) he⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun z => ∃ b ∈ B, z - b ∈ I ^ (n + 1 + 1)) hx ?_ ?_
    · intro x hx y hy
      obtain ⟨b, hb, he⟩ := ih x hx
      obtain ⟨c, hc, hf⟩ := h y
      have h₁ : (x - b) * y ∈ I ^ (n + 1 + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul he hy
      have h₂ : b ∈ I ^ n := by
        have h₀ := (I ^ n).sub_mem hx
          (Ideal.pow_le_pow_right (Nat.le_succ n) he)
        rwa [sub_sub_cancel] at h₀
      have h₃ : b * (y - c) ∈ I ^ (n + 1 + 1) := by
        rw [show n + 1 + 1 = n + 2 from rfl, pow_add]
        exact Ideal.mul_mem_mul h₂ hf
      refine ⟨b * c, B.mul_mem hb hc, ?_⟩
      rw [show x * y - b * c = (x - b) * y + b * (y - c) by ring]
      exact (I ^ _).add_mem h₁ h₃
    · intro x y hx hy
      obtain ⟨b, hb, he⟩ := hx
      obtain ⟨c, hc, hf⟩ := hy
      refine ⟨b + c, B.add_mem hb hc, ?_⟩
      rw [add_sub_add_comm]
      exact (I ^ _).add_mem he hf

/-- Lift representatives all the way to the nilpotence index. -/
theorem full {d : ℕ} (hd : I ^ d = ⊥) (h : ∀ x : A, ∃ y ∈ B, x - y ∈ I ^ 2) :
    B = ⊤ := by
  have step (x : A) (n : ℕ) : ∃ y ∈ B, x - y ∈ I ^ n := by
    induction n with
    | zero => exact ⟨0, B.zero_mem, by rw [pow_zero, Ideal.one_eq_top]; trivial⟩
    | succ n ih =>
      obtain ⟨y, hy, he⟩ := ih
      obtain ⟨z, hz, hf⟩ := layer B I h n _ he
      exact ⟨y + z, B.add_mem hy hz, by rwa [← sub_sub]⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, he⟩ := step x d
  rw [hd, Ideal.mem_bot, sub_eq_zero] at he
  exact he.symm ▸ hy

/-- It is enough to express the original generators in the proposed
parameters modulo the square of the ideal. -/
theorem generated {d : ℕ} (hd : I ^ d = ⊥) {x : σ → A}
    (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (hg : ∀ j, Ideal.Quotient.mkₐ k (I ^ 2) (x j) ∈
      B.map (Ideal.Quotient.mkₐ k (I ^ 2))) : B = ⊤ := by
  let q := Ideal.Quotient.mkₐ k (I ^ 2)
  have ht : Algebra.adjoin k (Set.range x) ≤ (B.map q).comap q := by
    apply Algebra.adjoin_le
    rintro _ ⟨j, rfl⟩
    exact hg j
  rw [hx] at ht
  apply full B I hd
  intro a
  have h : q a ∈ B.map q := ht (show a ∈ (⊤ : Subalgebra k A) from trivial)
  obtain ⟨b, hb, he⟩ := Subalgebra.mem_map.mp h
  exact ⟨b, hb, Ideal.Quotient.eq.mp he.symm⟩

end
end SectionConjecture.LogBound.Equations.Jet
