import SectionConjecture.LogBound.JointPlan.Centres.Outputs
import SectionConjecture.LogBound.Complexity.Mass

/-!
# Displacing the shared scalar multipliers

Trrank 165–198. Estimate the Taylor jets in the full ambient algebra.
The two lists may use different centres. On the arc, the time correction
is held fixed when displacing the point. No claim about the ranks of
nearby matrices is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet MvPolynomial

section Taylor

variable {σ : Type} [Finite σ] {n : ℕ} {β δ : ℝ} {x y : σ → ℂ}

private theorem norm_jetCoeff_coord_sub_le (j : σ) :
    ‖jetCoeff σ n (Ambient.coord n x j - Ambient.coord n y j)‖ ≤ ‖x j - y j‖ := by
  rw [Ambient.coord, Ambient.coord, add_sub_add_left_eq_sub, ← map_sub,
    Algebra.algebraMap_eq_smul_one, map_smul, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) norm_jetCoeff_one_le

set_option maxHeartbeats 400000 in
/-- Strip one factor from the monomial. The two summands pay respectively
for the change of the remaining product and the change of this factor. -/
theorem norm_jetCoeff_taylor_sub_monomial_le
    (hβ : 1 ≤ β) (hx : ∀ j, 1 + ‖x j‖ ≤ β) (hy : ∀ j, 1 + ‖y j‖ ≤ β)
    (hδ : 0 ≤ δ) (hd : ∀ j, ‖x j - y j‖ ≤ δ) (k : ℕ) (m : σ →₀ ℕ) (hm : m.degree = k) :
    ‖jetCoeff σ n (Ambient.taylor n x (monomial m 1) - Ambient.taylor n y (monomial m 1))‖ ≤
      (k : ℝ) * δ * (Fintype.card (Low σ n) * β) ^ k := by
  have hb := zero_le_one.trans hβ
  induction k generalizing m with
  | zero =>
    rw [(Finsupp.degree_eq_zero_iff m).mp hm, monomial_zero', C_1, map_one, map_one,
      sub_self, map_zero, norm_zero, Nat.cast_zero, zero_mul, zero_mul]
  | succ k ih =>
    obtain ⟨j, hj⟩ : m.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      simp at hm
    have le : Finsupp.single j 1 ≤ m := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
    have split : m = (m - Finsupp.single j 1) + Finsupp.single j 1 :=
      (tsub_add_cancel_of_le le).symm
    have deg : (m - Finsupp.single j 1).degree = k := by
      rw [split, map_add, Finsupp.degree_single] at hm
      omega
    let p := monomial (m - Finsupp.single j 1) (1 : ℂ)
    let X₀ := Ambient.taylor n x p
    let Y₀ := Ambient.taylor n y p
    let L : ℝ := Fintype.card (Low σ n)
    have hL : 0 ≤ L := Nat.cast_nonneg _
    have hX : Ambient.taylor n x (X j) = Ambient.coord n x j := aeval_X _ _
    have hY : Ambient.taylor n y (X j) = Ambient.coord n y j := aeval_X _ _
    rw [split, monomial_add_single, pow_one, map_mul, map_mul, hX, hY]
    have eq : X₀ * Ambient.coord n x j - Y₀ * Ambient.coord n y j =
        (X₀ - Y₀) * Ambient.coord n x j + Y₀ * (Ambient.coord n x j - Ambient.coord n y j) := by
      ring
    rw [eq, map_add]
    refine (norm_add_le _ _).trans ((add_le_add (norm_jetCoeff_mul_le _ _)
      (norm_jetCoeff_mul_le _ _)).trans ?_)
    have diff : ‖jetCoeff σ n (X₀ - Y₀)‖ ≤ (k : ℝ) * δ * (L * β) ^ k := ih _ deg
    have old : ‖jetCoeff σ n Y₀‖ ≤ (L * β) ^ k :=
      norm_jetCoeff_taylor_monomial_le y hb hy _ _ deg
    have err : ‖jetCoeff σ n (Ambient.coord n x j - Ambient.coord n y j)‖ ≤ δ * β :=
      (norm_jetCoeff_coord_sub_le j).trans ((hd j).trans (le_mul_of_one_le_right hδ hβ))
    calc
      _ ≤ L * ((k * δ * (L * β) ^ k) * β) + L * ((L * β) ^ k * (δ * β)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (mul_le_mul diff
            ((norm_jetCoeff_coord_le x j).trans (hx j)) (norm_nonneg _) (by positivity)) hL)
          (mul_le_mul_of_nonneg_left (mul_le_mul old err (norm_nonneg _) (by positivity)) hL)
      _ = _ := by rw [Nat.cast_succ, pow_succ]; dsimp only [L]; ring

set_option maxHeartbeats 400000 in
/-- Uniform in all coefficients below order n, including the constant term. -/
theorem norm_jetCoeff_taylor_sub_le
    (hβ : 1 ≤ β) (hx : ∀ j, 1 + ‖x j‖ ≤ β) (hy : ∀ j, 1 + ‖y j‖ ≤ β)
    (hδ : 0 ≤ δ) (hd : ∀ j, ‖x j - y j‖ ≤ δ)
    {D : ℕ} (p : MvPolynomial σ ℂ) (hp : p.totalDegree ≤ D) :
    ‖jetCoeff σ n (Ambient.taylor n x p - Ambient.taylor n y p)‖ ≤
      Complexity.mass (NormedField.toAbsoluteValue ℂ) p *
        ((D : ℝ) * δ * (((Fintype.card (Low σ n) : ℝ) + 1) * β) ^ D) := by
  have hb := zero_le_one.trans hβ
  have hs : p = ∑ m ∈ p.support, p.coeff m • monomial m (1 : ℂ) := by
    simp only [smul_monomial, smul_eq_mul, mul_one]
    exact p.as_sum
  have eq : jetCoeff σ n (Ambient.taylor n x p - Ambient.taylor n y p) =
      ∑ m ∈ p.support, p.coeff m • jetCoeff σ n
        (Ambient.taylor n x (monomial m 1) - Ambient.taylor n y (monomial m 1)) := by
    conv_lhs => rw [hs]
    simp only [map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  have mass : Complexity.mass (NormedField.toAbsoluteValue ℂ) p =
      ∑ m ∈ p.support, ‖p.coeff m‖ := rfl
  rw [eq, mass, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m hm => ?_
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_left
    ((norm_jetCoeff_taylor_sub_monomial_le hβ hx hy hδ hd _ m rfl).trans ?_) (norm_nonneg _)
  have mm : m.degree ≤ D := by
    rw [Finsupp.degree_apply]
    exact (le_totalDegree hm).trans hp
  let L : ℝ := Fintype.card (Low σ n)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have hpow : (L * β) ^ m.degree ≤ ((L + 1) * β) ^ D :=
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb) _).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by linarith) hβ) mm)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr mm) hδ) hpow
    (by positivity) (by positivity)

/-- An exponential coordinate error loses only the logarithmic mass, degree
and radius allowances. The degree can vary with the sample. -/
theorem jetBound_taylor_sub_exp {A B E : ℝ} {D : ℕ}
    (hβ : 1 ≤ β) (hx : ∀ j, 1 + ‖x j‖ ≤ β) (hy : ∀ j, 1 + ‖y j‖ ≤ β)
    (hd : ∀ j, ‖x j - y j‖ ≤ Real.exp (-E))
    (p : MvPolynomial σ ℂ) (hp : p.totalDegree ≤ D)
    (mass : Complexity.mass (NormedField.toAbsoluteValue ℂ) p * D ≤ Real.exp A)
    (radius : ((Fintype.card (Low σ n) : ℝ) + 1) * β ≤ Real.exp B) :
    JetBound (Real.exp (-E + A + D * B)) (Ambient.taylor n x p - Ambient.taylor n y p) := by
  have hb := zero_le_one.trans hβ
  apply jetBound_of_norm_le
  refine (norm_jetCoeff_taylor_sub_le hβ hx hy (Real.exp_pos _).le hd p hp).trans ?_
  rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
  calc
    _ = Real.exp (-E) * (Complexity.mass (NormedField.toAbsoluteValue ℂ) p * D) *
        (((Fintype.card (Low σ n) : ℝ) + 1) * β) ^ D := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left mass (Real.exp_pos _).le)
      (pow_le_pow_left₀ (by positivity) radius _) (by positivity) (by positivity)

end Taylor

section Columns

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {A : HodgeData S H} {arc : Bool}

/-- The point slots embed in the output slots without increasing any
coefficient. Monomials involving an extra slot have coefficient zero. -/
theorem HodgeData.pointMap_jetBound (A : HodgeData S H) (i : Fin R)
    {B : ℝ} (hB : 0 ≤ B) {x : Ambient.Space ℂ A.jets.pointVariables.α (i.val + 1)}
    (hx : JetBound B x) : JetBound B (A.pointMap i x) := by
  obtain ⟨p, rfl, hp⟩ := hx
  rw [A.pointMap_proj]
  refine ⟨_, rfl, ?_⟩
  let f := fun j => A.outputCoordinates (.inl j)
  have inj : Function.Injective f := fun _ _ e =>
    Sum.inl_injective (A.outputCoordinates.injective e)
  intro m hm
  change ‖coeff m (rename f p)‖ ≤ B
  by_cases e : ∃ u : A.jets.pointVariables.α →₀ ℕ, u.mapDomain f = m
  · obtain ⟨u, rfl⟩ := e
    have hr : coeff (u.mapDomain f) (rename f p) = coeff u p :=
      coeff_rename_mapDomain f inj p u
    rw [hr]
    rw [Finsupp.degree_mapDomain] at hm
    exact hp u hm
  · have hr : coeff m (rename f p) = 0 :=
      coeff_rename_eq_zero f p m fun u hu => (e ⟨u, hu⟩).elim
    rw [hr, norm_zero]
    exact hB

namespace Location

variable (b : Location A arc)

/-- The extra time list stays at its original argument. Only the shared
point multiplier sees the arithmetic displacement. -/
def displacedEquation (i : Fin R) (j : S.equations.α) (x : A.jets.pointVariables.α → ℂ) :
    Ambient.Joint A.jets.pointVariables.α i.val :=
  JetArc.polynomialColumn x (A.jets.equationColumn j) -
    if arc = true then (A.jets.arc i).timeCorrection
      (JetArc.polynomialColumn b.point (A.jets.equationColumn j)) else 0

theorem displacedEquation_sub (i : Fin R) (j : S.equations.α) (x : A.jets.pointVariables.α → ℂ) :
    b.displacedEquation i j x - b.equation i j =
      JetArc.pointColumn
        (Ambient.taylor (i.val + 1) x (A.jets.equationColumn j) -
          Ambient.taylor (i.val + 1) b.point (A.jets.equationColumn j)) := by
  have eq : b.equation i j = b.displacedEquation i j b.point := by
    by_cases h : arc = true
    · simp only [equation, displacedEquation, h, if_true, JetArc.graphColumn, LinearMap.sub_apply,
        LinearMap.id_apply]
    · simp [equation, displacedEquation, h]
  rw [eq, displacedEquation, displacedEquation, sub_sub_sub_cancel_right]
  exact Prod.ext rfl (sub_zero _)

/-- The bound applies to the actual equation column in output coordinates
on either branch, before any restriction. -/
theorem displacedEquation_bound (i : Fin R) (j : S.equations.α)
    {x : A.jets.pointVariables.α → ℂ} {β M B E : ℝ} {D : ℕ}
    (hβ : 1 ≤ β) (hx : ∀ l, 1 + ‖x l‖ ≤ β) (hy : ∀ l, 1 + ‖b.point l‖ ≤ β)
    (hd : ∀ l, ‖x l - b.point l‖ ≤ Real.exp (-E))
    (hp : (A.jets.equationColumn j).totalDegree ≤ D)
    (mass : Complexity.mass (NormedField.toAbsoluteValue ℂ) (A.jets.equationColumn j) * D ≤
      Real.exp M)
    (radius : ((Fintype.card (Low A.jets.pointVariables.α (i.val + 1)) : ℝ) + 1) * β ≤
      Real.exp B) :
    JetBound (Real.exp (-E + M + D * B))
      (A.includeJet i (b.displacedEquation i j x) - A.includeJet i (b.equation i j)) := by
  rw [← A.includeJet_sub, b.displacedEquation_sub]
  simp only [HodgeData.includeJet, JetArc.pointColumn, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero]
  exact A.pointMap_jetBound i (Real.exp_pos _).le
    (jetBound_taylor_sub_exp hβ hx hy hd _ hp mass radius)

end Location
end Columns

end SectionConjecture.LogBound.JointPlan.Centres
