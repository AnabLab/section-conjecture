import SectionConjecture.LogBound.JointPlan.Centres.LogTaylorVariation
import SectionConjecture.LogBound.JointPlan.Centres.SampledConversion
import SectionConjecture.LogBound.JointPlan.Centres.MultipliedCopy

/-!
# The scalar columns in the normalized logarithmic chart

Use the full ramp polynomial. The stationary components are equal
after conversion, even when the point slots move. This leaves a
single polynomial difference for each shared equation, monomial
or copied Lie multiplier.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns

open Equations.Jet MvPolynomial Coding

variable {σ : Type} {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

def rampPolynomial (R : ℕ) (u f : σ) : MvPolynomial σ ℂ :=
  C (R.factorial : ℂ) * X u * X f ^ R

theorem taylor_rampPolynomial (n R : ℕ) (y : σ → ℂˣ) (u f : σ) :
    Ambient.taylor n (fun j => (y j).val) (rampPolynomial R u f) =
      (rampAt y u f R n).val := by
  rw [rampPolynomial, Ambient.taylor, map_mul, map_mul, map_pow, aeval_C, aeval_X, aeval_X] <;> rfl

theorem logTaylor_rampPolynomial (n R : ℕ) (τ : ℂˣ) {y z : σ → ℂˣ} (u f : σ)
    (hu : y u = z u) (hf : y f = z f) :
    logTaylor n τ y (rampPolynomial R u f) = logTaylor n τ z (rampPolynomial R u f) := by
  have hc (x : σ → ℂˣ) : logTaylor n τ x (C (R.factorial : ℂ)) =
      algebraMap ℂ (Ambient.Space ℂ σ (n + 1)) (R.factorial : ℂ) :=
    (logTaylor n τ x).commutes _
  simp only [rampPolynomial, map_mul, map_pow, logTaylor_X, hu, hf, hc]

variable (A : HodgeData S H) (i : Fin R) (τ : ℂˣ)
    (y z : A.outputVariables.α → ℂˣ) (u f : A.outputVariables.α)

/-- Recover the full point tuple from the output slots. -/
def pointValues (l : A.jets.pointVariables.α) : ℂ :=
  (y (A.outputCoordinates (.inl l))).val

/-- The shared scalar polynomial, with the original ramp and labels. -/
def sharedPolynomial (g : MvPolynomial A.jets.pointVariables.α ℂ) :
    MvPolynomial A.outputVariables.α ℂ :=
  rampPolynomial R u f * rename (fun l => A.outputCoordinates (.inl l)) g

/-- Multiplication by the full common unit and passage to log jets,
without a restriction on the input jet. -/
def normalizedJoint :
    Ambient.Joint A.jets.pointVariables.α i.val →ₗ[ℂ]
      Ambient.Space ℂ A.outputVariables.α (i.val + 1) :=
  (logChange i.val τ (fun j => some (y j))).symm.toLinearMap ∘ₗ
    LinearMap.mulLeft ℂ (rampAt y u f R (i.val + 1)).val ∘ₗ A.includeJetL i

theorem normalizedJoint_apply (x : Ambient.Joint A.jets.pointVariables.α i.val) :
    normalizedJoint A i τ y u f x =
      (logChange i.val τ (fun j => some (y j))).symm
        ((rampAt y u f R (i.val + 1)).val * A.includeJet i x) := rfl

theorem pointMap_taylor (g : MvPolynomial A.jets.pointVariables.α ℂ) :
    A.pointMap i (Ambient.taylor (i.val + 1) (pointValues A y) g) =
      Ambient.taylor (i.val + 1) (fun j => (y j).val)
        (rename (fun l => A.outputCoordinates (.inl l)) g) := by
  have hd (l : A.jets.pointVariables.α) :
      A.pointMap i (Ambient.delta ℂ A.jets.pointVariables.α (i.val + 1) l) =
      Ambient.delta ℂ A.outputVariables.α (i.val + 1) (A.outputCoordinates (.inl l)) :=
    aeval_X (fun k => Ambient.delta ℂ A.outputVariables.α (i.val + 1)
      (A.outputCoordinates (.inl k))) l
  simp only [Ambient.taylor, comp_aeval_apply, aeval_rename]
  apply congrArg (fun q => aeval q g)
  funext l
  simp only [Function.comp_apply, Ambient.coord, map_add, AlgHom.commutes, hd, pointValues]

theorem normalizedJoint_polynomial (g : MvPolynomial A.jets.pointVariables.α ℂ) :
    normalizedJoint A i τ y u f (JetArc.polynomialColumn (pointValues A y) g) =
      logTaylor i.val τ y (sharedPolynomial A u f g) := by
  rw [normalizedJoint_apply]
  simp only [JetArc.polynomialColumn, JetArc.pointColumn, HodgeData.includeJet,
    Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, pointMap_taylor]
  change _ = (logChange i.val τ (fun j => some (y j))).symm
    (Ambient.taylor (i.val + 1) (fun j => (y j).val) (sharedPolynomial A u f g))
  rw [sharedPolynomial, map_mul, map_mul, taylor_rampPolynomial, ← map_mul]

set_option maxHeartbeats 400000 in
/-- Each time correction cancels exactly, regardless of its size. -/
theorem normalizedJoint_time (hu : y u = z u) (hf : y f = z f)
    (ht : y (A.outputCoordinates (.inr ())) = z (A.outputCoordinates (.inr ())))
    (x : Ambient.Joint A.jets.pointVariables.α i.val)
    (hx : x ∈ Ambient.time A.jets.pointVariables.α i.val) :
    normalizedJoint A i τ y u f x = normalizedJoint A i τ z u f x := by
  have hr := logTaylor_rampPolynomial i.val R τ u f hu hf
  unfold logTaylor at hr
  rw [AlgHom.comp_apply, AlgHom.comp_apply, taylor_rampPolynomial, taylor_rampPolynomial] at hr
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_prod.mp hx).1
  rw [normalizedJoint_apply, normalizedJoint_apply, map_mul, map_mul]
  refine congrArg₂ (· * ·) hr ?_
  simp only [HodgeData.includeJet, ← hc, map_add, map_smul, map_one,
    map_sum, map_pow, logChange_symm_delta, ht]

variable {A} {arc : Bool} (b : Location A arc)

/-- The arithmetic equation is sampled on the displaced point; its
time subtraction uses the unaltered arc. The result is the difference
of normalized shared polynomials. -/
theorem normalizedJoint_equation_sub (hu : y u = z u) (hf : y f = z f)
    (ht : y (A.outputCoordinates (.inr ())) = z (A.outputCoordinates (.inr ())))
    (hz : pointValues A z = b.point) (j : S.equations.α) :
    normalizedJoint A i τ y u f (b.displacedEquation i j (pointValues A y)) -
      normalizedJoint A i τ z u f (b.equation i j) =
    logTaylor i.val τ y (sharedPolynomial A u f (A.jets.equationColumn j)) -
      logTaylor i.val τ z (sharedPolynomial A u f (A.jets.equationColumn j)) := by
  let t : Ambient.Joint A.jets.pointVariables.α i.val :=
    if arc = true then (A.jets.arc i).timeCorrection
      (JetArc.polynomialColumn b.point (A.jets.equationColumn j)) else 0
  have tm : t ∈ Ambient.time A.jets.pointVariables.α i.val := by
    unfold t
    split
    · exact ((A.jets.arc i).arc.substitute
        (JetArc.polynomialColumn b.point (A.jets.equationColumn j))).property
    · exact Submodule.zero_mem _
  have eq : b.equation i j = JetArc.polynomialColumn (pointValues A z)
      (A.jets.equationColumn j) - t := by
    rw [hz]
    change b.equation i j = b.displacedEquation i j b.point
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [Location.displacedEquation_sub, sub_self] <;> rfl
  rw [eq]
  change normalizedJoint A i τ y u f
    (JetArc.polynomialColumn (pointValues A y) (A.jets.equationColumn j) - t) - _ = _
  rw [map_sub, map_sub, normalizedJoint_time A i τ y z u f hu hf ht t tm,
    sub_sub_sub_cancel_right, normalizedJoint_polynomial, normalizedJoint_polynomial]

/-- The marked Lie slot stores one plus the Lie value. -/
def liePolynomial (A : HodgeData S H) (μ : Request h d) :
    MvPolynomial A.jets.pointVariables.α ℂ :=
  ∏ j, (X (A.jets.torusAndLie (.inr j)) - 1) ^ μ.exp j

/-- An arbitrary displaced Lie column need not have a compatible new
horizontal logarithm lift. At the ideal point this same formula is
the actual copied multiplier of the torus extension. -/
theorem logTaylor_copiedMultiplier (L : A.outputVariables.α → ℂ)
    (hy : pointValues A y = b.point) (μ : Request h d) :
    logTaylor i.val τ y (sharedPolynomial A u f (liePolynomial A μ)) =
      ((torusAt b τ y L u f).outputChange i).symm
        (copiedMultiplier (torusAt b τ y L u f) i μ) := by
  rw [← normalizedJoint_polynomial, normalizedJoint_apply]
  have hp : Ambient.taylor (i.val + 1) (pointValues A y) (liePolynomial A μ) =
      ∏ l, (b.relative i).lie l ^ μ.exp l := by
    rw [hy]
    simp only [liePolynomial, Ambient.taylor, map_prod, map_pow, map_sub, aeval_X, map_one] <;> rfl
  simp only [JetArc.polynomialColumn, JetArc.pointColumn, HodgeData.includeJet, hp,
    Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] <;> rfl

end SectionConjecture.LogBound.JointPlan.Centres.FactorialColumns
