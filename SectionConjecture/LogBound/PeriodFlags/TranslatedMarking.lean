import SectionConjecture.LogBound.PeriodFlags.SignedPathGenerators

/-!
# Translating the arc marking by a complex cycle vector

The torsion displacement was absorbed at the original endpoint.
A further displacement subtracts its period coordinates from the
variables of the arc only. Translation fixes the linear parts, hence
it preserves the conjugacy condition on the graded piece.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.PeriodMarking

open MvPolynomial Matrix

variable {h : ℕ} {e : Even h}

private def subtractCycles (u : Fin h → ℂ) :
    MvPolynomial (Fin h) ℂ ≃ₐ[ℂ] MvPolynomial (Fin h) ℂ :=
  AlgEquiv.ofAlgHom (aeval (fun i => X i - C (u i))) (aeval (fun i => X i + C (u i)))
    (by apply algHom_ext; intro i; simp [aeval_C])
    (by apply algHom_ext; intro i; simp [aeval_C])

private theorem subtractCycles_diff (u : Fin h → ℂ)
    (p : MvPolynomial (Fin h) ℂ) (hp : p.totalDegree ≤ 1) :
    (subtractCycles u p - p).totalDegree ≤ 0 := by
  classical
  change (aeval (fun i => X i - C (u i)) p - p).totalDegree ≤ 0
  rw [p.as_sum, map_sum, ← Finset.sum_sub_distrib]
  refine totalDegree_finsetSum_le fun s hs => ?_
  have hd : s.degree ≤ 1 := (le_totalDegree hs).trans hp
  rcases Nat.eq_zero_or_pos s.degree with h₀ | h₁
  · rw [(Finsupp.degree_eq_zero_iff _).mp h₀, monomial_zero', aeval_C, algebraMap_eq,
      sub_self, totalDegree_zero]
  have hr : s ∈ Set.range (fun i => Finsupp.single i (1 : ℕ)) := by
    rw [Finsupp.range_single_one]
    exact le_antisymm hd h₁
  obtain ⟨i, rfl⟩ := hr
  rw [← C_mul_X_eq_monomial, map_mul, aeval_C, algebraMap_eq, aeval_X, mul_sub,
    sub_right_comm, sub_self, zero_sub, totalDegree_neg, ← map_mul, totalDegree_C]

/-- Change variables by subtracting a cycle vector. -/
def translate (m : PeriodMarking e) (u : Fin h → ℂ) : PeriodMarking e where
  coord := m.coord.trans (subtractCycles u)
  degree i := by
    let p := m.coord (X i)
    change (subtractCycles u p).totalDegree ≤ 1
    rw [← sub_add_cancel (subtractCycles u p) p]
    exact (totalDegree_add _ _).trans (max_le
      ((subtractCycles_diff u p (m.degree i)).trans (Nat.zero_le _)) (m.degree i))
  conjugate i := by
    let p := m.coord (X i)
    let q := m.coord (X (swapIndices e i))
    let T := subtractCycles u
    let σ := MvPolynomial.map (starRingEnd ℂ) (σ := Fin h)
    have left : (σ (T p - p)).totalDegree ≤ 0 :=
      (totalDegree_le_of_support_subset (support_map_subset _ _)).trans
        (subtractCycles_diff u p (m.degree i))
    have right : (T q - q).totalDegree ≤ 0 :=
      subtractCycles_diff u q (m.degree _)
    change (σ (T p) - T q).totalDegree ≤ 0
    rw [show σ (T p) - T q = σ (T p - p) + (σ p - q) - (T q - q) by rw [map_sub]; abel]
    exact (totalDegree_sub _ _).trans
      (max_le ((totalDegree_add _ _).trans (max_le left (m.conjugate i))) right)

theorem translate_coord (m : PeriodMarking e) (u : Fin h → ℂ)
    (p : MvPolynomial (Fin h) ℂ) :
    (m.translate u).coord p = aeval (fun i => X i - C (u i)) (m.coord p) := rfl

/-- Leave the common marking unchanged and shift only the torsion chart. -/
def shiftArc (m : Bool → PeriodMarking e) (u : Fin h → ℂ) (arc : Bool) : PeriodMarking e :=
  if arc then (m true).translate u else m false

@[simp] theorem shiftArc_false (m : Bool → PeriodMarking e) (u : Fin h → ℂ) :
    shiftArc m u false = m false := rfl

@[simp] theorem shiftArc_true (m : Bool → PeriodMarking e) (u : Fin h → ℂ) :
    shiftArc m u true = (m true).translate u := rfl

/-- Both signed period columns, after restoring the sample displacement
on the arc. The two absolute period matrices are allowed to differ. -/
theorem shiftArc_generator (m : Bool → PeriodMarking e)
    (Ω : Bool → Matrix (Fin h) (Fin h) ℂ) (ℓ : Bool → Fin h → ℂ)
    (M : Matrix (Fin h) (Fin h) ℂ) (inv : (Ω true)ᵀ * M = 1)
    (common : ∀ j : Fin h, j.val < h / 2 →
      (m false).coord (X j) = ShortTranslations.affine (Ω false)ᵀ (-(ℓ false)) j)
    (arc : ∀ j : Fin h, j.val < h / 2 →
      (m true).coord (X j) = (∑ i, C (Ω true i j) * X i))
    (b : Bool) (j : Fin h) (hj : j.val < h / 2) :
    (shiftArc m (M *ᵥ ℓ true) b).coord (X j) =
      ShortTranslations.affine (Ω b)ᵀ (-(ℓ b)) j := by
  cases b with
  | false => exact common j hj
  | true =>
    rw [shiftArc_true, translate_coord, signed_affine]
    have eq : (m true).coord (X j) = (∑ i, C (Ω true i j) * X i) - C ((0 : Fin h → ℂ) j) := by
      simpa using arc j hj
    simpa only [Pi.zero_apply, zero_add] using translate_signed inv 0 (ℓ true) j _ eq

end SectionConjecture.LogBound.JointPlan.Centres.PeriodMarking


namespace SectionConjecture.LogBound.TorusSamples.Reserved.Paths

open MvPolynomial Matrix JointPlan.Centres JointPlan.Centres.PeriodMarking

variable {h : ℕ} (p : Paths h) (e : Even h)

/-- The same shift supplies both generator tests for the sampled row. -/
theorem sampled_generator (Ω : Bool → Matrix (Fin h) (Fin h) ℂ) (ℓ : Bool → Fin h → ℂ)
    (M : Matrix (Fin h) (Fin h) ℂ) (inv : (Ω true)ᵀ * M = 1)
    (col : ∀ b i j, Ω b i (holomorphic e j) = p.basis b (Pi.single i 1) j)
    (row : ∀ j, ℓ false (holomorphic e j) = p.log false j)
    (b : Bool) (j : Fin h) (hj : j.val < h / 2) :
    (shiftArc (p.marking e) (M *ᵥ ℓ true) b).coord (X j) =
      ShortTranslations.affine (Ω b)ᵀ (-(ℓ b)) j := by
  refine shiftArc_generator (p.marking e) Ω ℓ M inv ?_ ?_ b j hj
  · intro i hi
    rw [signed_affine]
    exact p.signed_generator e false _ _ (col false) row i hi
  · intro i hi
    simpa using p.signed_generator e true _ 0 (col true) (fun _ => rfl) i hi

end SectionConjecture.LogBound.TorusSamples.Reserved.Paths

namespace SectionConjecture.LogBound.MarkedLimits.BoxLogs

open MvPolynomial Matrix JointPlan.Centres JointPlan.Centres.PeriodMarking

variable {g N M : ℕ} {B : Trace.Basis g} {reads : Trace.Space g → Trace.Space g → Prop}
    (logs : BoxLogs g N M B reads) {m : Bool → PeriodMarking (even_two_mul g)}

theorem sampled_generator (read : logs.Read m)
    (Ω : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ) (ℓ : Bool → Fin (2 * g) → ℂ)
    (inv : Matrix (Fin (2 * g)) (Fin (2 * g)) ℂ) (back : Ωᵀ * inv = 1)
    (col : ∀ i j, Ω i (holomorphic (even_two_mul g) j) = fromBox B (Pi.single i 1) j)
    (row : ∀ j, ℓ false (holomorphic (even_two_mul g) j) = logFromBox (N • logs.rootLog) j)
    (b : Bool) (j : Fin (2 * g)) (hj : j.val < 2 * g / 2) :
    (shiftArc m (inv *ᵥ ℓ true) b).coord (X j) =
      ShortTranslations.affine Ωᵀ (-(ℓ b)) j := by
  rw [signed_affine]
  cases b with
  | false => exact logs.signed_generator read false Ω _ col row j hj
  | true => exact logs.signed_arc_sample read back col (ℓ true) j hj

end SectionConjecture.LogBound.MarkedLimits.BoxLogs
