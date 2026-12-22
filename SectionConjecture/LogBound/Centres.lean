import SectionConjecture.LogBound.FreeCoordinate

/-!
# The distinguished centres in §11

Remove the normalization and auxiliary line after constructing the family.
The field of definition can be fixed at the start by including its generators
as extra coordinates. Those coordinates eventually agree exactly.
-/

open Filter Topology MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation

namespace SectionConjecture.LogBound.Approximation

noncomputable section

variable {p : ℕ} [Fact p.Prime] {ι : Type}

/-- Recover original coordinates, discarding the free coordinate. -/
def recover (b : ℕ) (u : Option ι → ℂ_[p]) (i : ι) : ℂ_[p] :=
  u (some i) / (p : ℂ_[p]) ^ b

theorem factor_ne (p : ℕ) [Fact p.Prime] (b : ℕ) : (p : ℂ_[p]) ^ b ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

@[simp] theorem recover_enlarged (x : ι → ℂ_[p]) (b : ℕ) (t : ℚ_[p]) :
    recover b (enlarged x b t) = x := by
  funext i
  exact mul_div_cancel_left₀ _ (factor_ne p b)

/-- A polynomial in the recovered coordinates becomes an integer polynomial
after clearing a fixed power of the normalization factor. -/
theorem clear (p : ℕ) [Fact p.Prime] (b : ℕ) (P : MvPolynomial ι ℤ) :
    ∃ (Q : MvPolynomial (Option ι) ℤ) (j : ℕ), ∀ u : Option ι → ℂ_[p],
      aeval u Q = ((p : ℂ_[p]) ^ b) ^ j * aeval (recover b u) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add P R hp hr =>
    obtain ⟨Q, j, hj⟩ := hp
    obtain ⟨S, l, hl⟩ := hr
    refine ⟨((p : MvPolynomial (Option ι) ℤ) ^ b) ^ l * Q +
      ((p : MvPolynomial (Option ι) ℤ) ^ b) ^ j * S, j + l, fun u => ?_⟩
    simp only [map_add, map_mul, map_pow, map_natCast, hj, hl, pow_add]
    ring
  | mul_X P i hp =>
    obtain ⟨Q, j, hj⟩ := hp
    refine ⟨Q * X (some i), j+1, fun u => ?_⟩
    rw [map_mul, hj, aeval_X, map_mul, aeval_X, pow_succ, recover]
    have h := factor_ne p b
    rw [mul_mul_mul_comm, mul_div_cancel₀ _ h]

variable [Fintype ι] {x : ι → ℂ_[p]}

/-- Prepared approximation to the input tuple. The retained subtuple
and the homothety do not depend on the scale. -/
structure Centres (x : ι → ℂ_[p]) where
  b : ℕ
  t : ℚ_[p]
  m : ℕ
  idx : Fin m → Option ι
  pos : 0 < m
  free : none ∈ Set.range idx
  unit : ∀ i, ‖enlarged x b t i‖ ≤ 1
  family : Family (enlarged x b t) idx

theorem centres_nonempty (x : ι → ℂ_[p]) : Nonempty (Centres x) := by
  obtain ⟨b, t, m, idx, hm, hi, hu, ⟨f⟩⟩ := start x
  exact ⟨⟨b, t, m, idx, hm, hi, hu, f⟩⟩

namespace Centres

variable (s : Centres x)

/-- The point b* on the distinguished sheet in the original coordinates. -/
def point (n : ℕ) : ι → ℂ_[p] := recover s.b (s.family.w n)

theorem equations :
    ∀ᶠ n in atTop, ∀ P : MvPolynomial ι ℤ, aeval x P = 0 → aeval (s.point n) P = 0 := by
  filter_upwards [relations s.family s.unit] with n hn
  intro P hP
  obtain ⟨Q, j, hj⟩ := clear p s.b P
  have hQ : aeval (enlarged x s.b s.t) Q = 0 := by rw [hj, recover_enlarged, hP, mul_zero]
  have hc := RingHom.mem_ker.mp (hn (RingHom.mem_ker.mpr hQ))
  rw [hj] at hc
  exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ (factor_ne p s.b))

theorem converges (i : ι) : Tendsto (fun n => s.point n i) atTop (𝓝 (x i)) := by
  have hc : Tendsto (fun n => s.family.w n (some i)) atTop
      (𝓝 (enlarged x s.b s.t (some i))) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => close s.family n (some i))
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (scale_tendsto s.family))
  have he := hc.div_const ((p : ℂ_[p]) ^ s.b)
  rw [show enlarged x s.b s.t (some i) / (p : ℂ_[p]) ^ s.b = x i from
    congrFun (recover_enlarged x s.b s.t) i] at he
  exact he

/-- Algebraic parameters appended to the tuple eventually do not move.
We isolate the required root in the finite set of its conjugates. -/
theorem fixes (i : ι) (hi : IsAlgebraic ℚ (x i)) :
    ∀ᶠ n in atTop, s.point n i = x i := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  obtain ⟨P, hp, hP⟩ := hi.restrictScalars ℤ
  let Q := Polynomial.aeval (X i : MvPolynomial ι ℤ) P
  have hQ (u : ι → ℂ_[p]) : aeval u Q = Polynomial.aeval (u i) P := by
    unfold Q
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
  have hc : IsClosed (P.rootSet ℂ_[p] \ {x i}) := (P.rootSet_finite ℂ_[p]).sdiff.isClosed
  have ho : (P.rootSet ℂ_[p] \ {x i})ᶜ ∈ 𝓝 (x i) :=
    hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [s.equations, (s.converges i).eventually ho] with n hn hmem
  by_contra hne
  have hroot : s.point n i ∈ P.rootSet ℂ_[p] := by
    apply Polynomial.mem_rootSet.mpr
    refine ⟨hp, ?_⟩
    rw [← hQ]
    exact hn Q (by rw [hQ, hP])
  exact hmem ⟨hroot, hne⟩

theorem fixes_all : ∀ᶠ n in atTop, ∀ i, IsAlgebraic ℚ (x i) → s.point n i = x i := by
  apply eventually_all.mpr
  intro i
  by_cases hi : IsAlgebraic ℚ (x i)
  · exact (s.fixes i hi).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => (hi h).elim

end Centres
end
end SectionConjecture.LogBound.Approximation
