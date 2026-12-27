import SectionConjecture.LogBound.InverseChart.Clearing
import SectionConjecture.LogBound.Complexity.Integral

/-!
# A fixed field and denominator for the inverse system

Trperiod 779–795. Only the finite system enters the choice of
field and denominator. It is harmless to enlarge the number field
or to use any positive multiple of the clearing integer.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open MvPowerSeries

variable {k J σ : Type} [Field k] [CharZero k]

/-- Elements of the chosen field integral over the rational integers. -/
def integers (F : IntermediateField ℚ k) : Subring k :=
  F.toSubfield.toSubring ⊓ (integralClosure ℤ k).toSubring

theorem mem_integers {F : IntermediateField ℚ k} {x : k} :
    x ∈ integers F ↔ x ∈ F ∧ IsIntegral ℤ x := Iff.rfl

theorem integers_nat (F : IntermediateField ℚ k) (n : ℕ) : (n : k) ∈ integers F :=
  ⟨F.natCast_mem _, (integralClosure ℤ k).natCast_mem _⟩

theorem multiple_mem {s : Set k} (G : Complexity.Ground s)
    {F : IntermediateField ℚ k} (hF : G.field ≤ F) {m : ℕ} (hm : G.den ∣ m)
    {x : k} (hx : x ∈ s) : (m : k) * x ∈ integers F := by
  obtain ⟨r, rfl⟩ := hm
  rw [Nat.cast_mul, mul_right_comm, mul_comm]
  exact (integers F).mul_mem (integers_nat F r)
    (mem_integers.mpr ⟨F.mul_mem (F.natCast_mem _) (hF (G.contains hx)), G.integral _ hx⟩)

namespace System

section

omit [CharZero k]

variable (S : System k J σ)

/-- Coefficient set of the linear and quadratic parts. -/
def data : Set k :=
  Set.range (fun e : σ × J => S.L e.1 e.2) ∪
    ⋃ i, ⋃ e, (S.P i e).coeff '' (S.P i e).support

theorem linear_mem (i : σ) (j : J) : S.L i j ∈ S.data :=
  Or.inl ⟨(i, j), rfl⟩

theorem poly_mem (i : σ) (e : σ × σ) {d : σ →₀ ℕ} (hd : d ∈ (S.P i e).support) :
    (S.P i e).coeff d ∈ S.data :=
  Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨e, d, hd, rfl⟩⟩)

theorem finite [Finite J] [Finite σ] : S.data.Finite :=
  (Set.finite_range _).union (Set.finite_iUnion fun i =>
    Set.finite_iUnion fun e => ((S.P i e).support.finite_toSet.image _))

end

variable [Fintype J] [Fintype σ] {S : System k J σ} {y : σ → MvPowerSeries J k}

/-- The scaled unknowns have coefficients divisible by the multiplier
inside the integers of the prescribed number field. -/
theorem Solves.integral (h : S.Solves X y) (h₀ : ∀ i, constantCoeff (y i) = 0)
    {s : Set k} (G : Complexity.Ground s) (hs : S.data ⊆ s)
    {F : IntermediateField ℚ k} (hF : G.field ≤ F) {m : ℕ} (hm : 0 < m) (hd : G.den ∣ m)
    (i : σ) (d : J →₀ ℕ) :
    coeff d ((m : k)⁻¹ • scale J (m ^ 2 : k) (y i)) ∈ integers F :=
  h.cleared h₀ (Nat.cast_ne_zero.mpr hm.ne') _ (integers_nat F m)
    (fun i j => multiple_mem G hF hd (hs (S.linear_mem i j)))
    (fun i e _ he => multiple_mem G hF hd (hs (S.poly_mem i e he))) i d

end System
end
end SectionConjecture.LogBound.InverseChart
