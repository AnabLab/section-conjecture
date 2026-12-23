import SectionConjecture.LogBound.TaylorHeight.Series

/-!
# From the mixed Cauchy estimate to Taylor heights

Theorem C.2 and Proposition C.3, equations (C.1)–(C.2)
(`eq:rbound`, `eq:slopes`). Use a common log sup bound on
all marked branches and express the radius in the original
coordinate. The layer loss only involves the initial root order.
-/

namespace SectionConjecture.LogBound.TaylorHeight

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Places
open Real (exp log)

namespace Cost

variable (base margin : Cost) (e₀ b : ℕ)

/-- The base chart cost already includes the fixed initial root.
The extra finite loss for b binary layers is e₀ b log |4|⁻¹.
The margin allows a smaller radius in the value group. -/
def radius : Cost where
  val v := base.val v + (e₀ * (b : ℝ)) * loss 4 v + margin.val v
  nonneg v := add_nonneg (add_nonneg (base.nonneg v)
    (mul_nonneg (by positivity) (loss_nonneg _ _))) (margin.nonneg v)
  light := (base.light.add ((light_loss 4).const_mul _)).add margin.light

/-- Only the fixed root order multiplies the logarithmic loss. -/
theorem mean_radius (μ : Law) :
    μ.mean (base.radius margin e₀ b).val =
      μ.mean base.val + e₀ * (b : ℝ) * log 4 + μ.mean margin.val := by
  unfold radius
  dsimp only
  rw [mean_add, mean_add, mean_const_mul, mean_loss]
  norm_num

/-- At a fixed place with |4| = 1 the number of layers disappears. -/
theorem radius_odd (v : FinitePlace) (hv : v.abv 4 = 1) :
    (base.radius margin e₀ b).val (.fin v) = base.val (.fin v) + margin.val (.fin v) := by
  simp [radius, loss_fin, hv]

end Cost

variable {n e D : ℕ} {A B : Cost} {m : ℝ} {c : Coefficients n}

/-- Equation (C.1) for each place at its chosen radius exp(−A).
The bound includes the archimedean Cauchy estimate. -/
def Cauchy (e : ℕ) (A B : Cost) (c : Coefficients n) : Prop :=
  ∀ I j (v : Place), v.abv (c I j) *
    exp (-(A.val v)) ^ (order I + power e j) ≤ exp (B.val v)

/-- The exponent can be replaced by its positive part after moving
the power of the radius to the upper bound. -/
theorem Cauchy.bounded (h : Cauchy e A B c)
    (hp : ∀ I j, c I j ≠ 0 → -m ≤ power e j) : Bounded e m A B c := by
  refine ⟨hp, fun I j v => ?_⟩
  have t := h I j v
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, neg_mul, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add] at t
  exact t.trans (Real.exp_le_exp.mpr (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add_right (le_max_right _ _) _) (A.nonneg v)) _))

/-- All orders of all markings use the same two costs. -/
theorem family [NeZero e] {Λ : Type*} (f : Λ → Coefficients n)
    (h : ∀ l, Cauchy e A B (f l))
    (hp : ∀ l I j, f l I j ≠ 0 → -m ≤ power e j) (hm : 0 ≤ m) :
    ∀ l i, i ≤ D → Bounded e (m + D) A.slope (A.offset B e D hm) (taylor e i (f l)) :=
  fun l _ hi => ((h l).bounded (hp l)).taylor hm hi

end
end SectionConjecture.LogBound.TaylorHeight
