import SectionConjecture.LogBound.JointPlan.Centres.SharedPolynomialPrice
import SectionConjecture.LogBound.Coding.RampPrice

/-!
# Shared equation columns at the two centres

Only the point coordinates and the stationary ramp and factorial
enter a shared polynomial. No estimates on unused output slots or
on the inverse of the small time and ramp coordinates are needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open Equations.Jet MvPolynomial Filter Scales Coding

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}
    {Q B E : ℝ}

section Mask

variable (A : HodgeData S H) (u f : A.outputVariables.α)

/-- Replace variables absent from the polynomial by the unit centre. -/
private def mask (y : A.outputVariables.α → ℂˣ) (j : A.outputVariables.α) : ℂˣ := by
  classical
  exact if j = u ∨ j = f ∨ ∃ l, j = A.outputCoordinates (.inl l) then y j else 1

private theorem mask_shared (n : ℕ) (τ : ℂˣ) (y : A.outputVariables.α → ℂˣ)
    (g : MvPolynomial A.jets.pointVariables.α ℂ) :
    logTaylor n τ (mask A u f y) (sharedPolynomial A u f g) =
      logTaylor n τ y (sharedPolynomial A u f g) := by
  have hr := logTaylor_rampPolynomial n R τ (y := mask A u f y) (z := y)
    u f (by simp [mask]) (by simp [mask])
  rw [sharedPolynomial, map_mul, map_mul, hr]
  refine congrArg (_ * ·) ?_
  rw [aeval_unique (logTaylor n τ (mask A u f y)), aeval_rename,
    aeval_unique (logTaylor n τ y), aeval_rename]
  refine congrArg (fun v => aeval v g) ?_
  funext j
  have hs : mask A u f y (A.outputCoordinates (.inl j)) = y (A.outputCoordinates (.inl j)) := by
    unfold mask
    exact if_pos (.inr (.inr ⟨j, rfl⟩))
  simp only [Function.comp_apply, logTaylor_X, hs]

end Mask

variable {A : HodgeData S H} (i : Fin R) (τ : ℂˣ)
    (y z : A.outputVariables.α → ℂˣ) (u f : A.outputVariables.α)

set_option maxHeartbeats 400000 in
theorem jetBound_shared_points (hQ : sharedThreshold A.outputVariables.α R τ ≤ Q)
    (hB : Q ≤ B) (hE : 0 ≤ E)
    (hu : y u = z u) (hf : y f = z f)
    (hu' : ‖(z u).val‖ ≤ Real.exp B) (hf' : ‖(z f).val‖ ≤ Real.exp B)
    (hz : ∀ j, ‖pointValues A z j‖ ≤ Real.exp B)
    (hd : ∀ j, ‖pointValues A y j - pointValues A z j‖ ≤ Real.exp (-E))
    (g : MvPolynomial A.jets.pointVariables.α ℂ) (hg : PolynomialSize Q g) :
    JetBound (Real.exp (-E + 9 * Q * B))
      (logTaylor i.val τ y (sharedPolynomial A u f g) -
        logTaylor i.val τ z (sharedPolynomial A u f g)) := by
  have hR : 1 + (R : ℝ) ≤ Q := (le_max_left _ _).trans ((le_max_left _ _).trans hQ)
  have hB₀ : 0 ≤ B := (show 0 ≤ 1 + (R : ℝ) by positivity).trans (hR.trans hB)
  rw [← mask_shared A u f i.val τ y g, ← mask_shared A u f i.val τ z g]
  refine jetBound_sharedPolynomial A i τ _ _ u f hQ hB hE ?_ ?_ g hg
  · intro j
    unfold mask
    split
    · rename_i hj
      rcases hj with rfl | rfl | ⟨l, rfl⟩
      · exact hu'
      · exact hf'
      exact hz l
    simpa only [Units.val_one, norm_one] using Real.one_le_exp hB₀
  · intro j
    unfold mask
    split
    · rename_i hj
      rcases hj with rfl | rfl | ⟨l, rfl⟩
      · rw [hu, sub_self, norm_zero]
        exact (Real.exp_pos _).le
      · rw [hf, sub_self, norm_zero]
        exact (Real.exp_pos _).le
      exact hd l
    rw [sub_self, norm_zero]
    exact (Real.exp_pos _).le

variable {arc : Bool} (b : Location A arc)

/-- This bound is uniform in the subtracted time correction. It is
valid with the ordinary equations or with the analytic arc equations. -/
theorem jetBound_equation_points (hQ : sharedThreshold A.outputVariables.α R τ ≤ Q)
    (hg : A.jets.EquationSize Q) (hB : Q ≤ B) (hE : 0 ≤ E)
    (hu : y u = z u) (hf : y f = z f)
    (ht : y (A.outputCoordinates (.inr ())) = z (A.outputCoordinates (.inr ())))
    (hu' : ‖(z u).val‖ ≤ Real.exp B) (hf' : ‖(z f).val‖ ≤ Real.exp B)
    (hp : pointValues A z = b.point) (hz : ∀ j, ‖b.point j‖ ≤ Real.exp B)
    (hd : ∀ j, ‖pointValues A y j - b.point j‖ ≤ Real.exp (-E)) (j : S.equations.α) :
    JetBound (Real.exp (-E + 9 * Q * B))
      (normalizedJoint A i τ y u f (b.displacedEquation i j (pointValues A y)) -
        normalizedJoint A i τ z u f (b.equation i j)) := by
  rw [normalizedJoint_equation_sub i τ y z u f b hu hf ht hp]
  exact jetBound_shared_points (A := A) i τ y z u f hQ hB hE hu hf hu' hf'
    (by rw [hp]; exact hz) (by rw [hp]; exact hd) _ (hg j)

/-- The forward norm bound uses the original ordinary test. The case
of a zero coordinate also follows from the floored logarithm. -/
theorem common_point_bound (p : Location A false) {D : Band} {k : ℝ}
    (good : OrdinaryAt D k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding)
    (j : A.jets.pointVariables.α) : ‖p.point j‖ ≤ Real.exp (k ^ (D.α + 10 * D.upper)) :=
  MarkedPivots.norm_upper (good.centre j)

private theorem low_card_eq {σ σ' : Type} [Finite σ] [Finite σ'] (e : σ ≃ σ') (n : ℕ) :
    Fintype.card (Low σ n) = Fintype.card (Low σ' n) := by
  have aux {ι ι' : Type} [Finite ι] [Finite ι'] (f : ι ≃ ι') :
      Fintype.card (Low ι n) ≤ Fintype.card (Low ι' n) := by
    let g : Low ι n → Low ι' n := fun m => ⟨m.val.mapDomain f, by
      rw [Finsupp.degree_mapDomain]
      exact m.prop⟩
    refine Fintype.card_le_of_injective g ?_
    intro m m' h
    exact Subtype.ext (Finsupp.mapDomain_injective f.injective (congrArg Subtype.val h))
  exact le_antisymm (aux e) (aux e.symm)

theorem sharedThreshold_equiv {σ σ' : Type} [Finite σ] [Finite σ']
    (e : σ ≃ σ') (R : ℕ) (τ : ℂˣ) :
    sharedThreshold σ R τ = sharedThreshold σ' R τ := by
  have h₁ : logChangeConstant σ R = logChangeConstant σ' R := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold logChangePrice
    rw [low_card_eq e (i.val + 1)]
  have h₂ : (∑ i : Fin R, logTaylorRadius σ i.val 3) =
      ∑ i : Fin R, logTaylorRadius σ' i.val 3 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold logTaylorRadius
    rw [low_card_eq e (i.val + 1)]
  rw [sharedThreshold, sharedThreshold, h₁, h₂]

variable (D : Band)

/-- With fixed arity the chart price, the extra ramp degree and
coefficient, and every fixed input degree satisfy the same cutoff. -/
theorem eventually_shared_threshold (N d R : ℕ) (τ : ℂˣ) :
    ∀ᶠ k : ℝ in atTop, ∀ (σ : Type) [Finite σ], Nat.card σ = N →
      sharedThreshold σ R τ ≤ k ^ (D.τ₁ / 2) ∧ (d : ℝ) ≤ k ^ (D.τ₁ / 2) ∧
        k ^ (D.τ₁ / 2) ≤ k ^ (D.α + 10 * D.upper) := by
  have ht : 0 < D.τ₁ / 2 := by
    have := D.gamma.1
    unfold Band.τ₁ Band.lower Band.upper
    positivity
  have hx : D.τ₁ / 2 ≤ D.α + 10 * D.upper := by
    unfold Band.τ₁ Band.lower Band.upper Band.α
    linarith [D.gamma.1, D.gamma.2]
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop ht).eventually_ge_atTop
    (max (sharedThreshold (Fin N) R τ) (d : ℝ))] with k hk hc
  intro σ inst hs
  have e : σ ≃ Fin N := (Finite.equivFin σ).trans (finCongr hs)
  rw [sharedThreshold_equiv e]
  exact ⟨(max_le_iff.mp hc).1, (max_le_iff.mp hc).2,
    Real.rpow_le_rpow_of_exponent_le hk hx⟩

/-- Even the constant in the error is absorbed in the remaining half
power of τ₁. The final exponent is strictly smaller than every admitted s. -/
theorem eventually_shared_loss :
    ∀ᶠ k : ℝ in atTop,
      9 * k ^ (D.τ₁ / 2) * k ^ (D.α + 10 * D.upper) ≤ k ^ (D.α + 10 * D.upper + D.τ₁) := by
  have ht : 0 < D.τ₁ / 2 := by
    have := D.gamma.1
    unfold Band.τ₁ Band.lower Band.upper
    positivity
  filter_upwards [eventually_gt_atTop 0, (tendsto_rpow_atTop ht).eventually_ge_atTop 9]
    with k hk hc
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hk, ← Real.rpow_add hk]
  congr 1
  ring

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
