import SectionConjecture.LogBound.PlaneAnchor.LinkLaws

/-!
# The pointwise tests of the Hom quotient

A single choice of the two corrections is used for surjectivity, the
limit matrix and the complete turn test, including the weight bounds.
The comparison on the complex side uses zero difference of logarithms.
The arithmetic turn uses exponent minus one.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LinkFrame

open Matrix Filter
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Coefficients
open OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
open scoped unitInterval Topology Matrix.Norms.Elementwise Kronecker

variable [Current] {H U : Hall} {e : Edge H.A U.A} {n : Type} [DecidableEq n] [Fintype n]
    {F : LinkFrame n} {X : Coeff U n} {R : Coeff U (Fin 2)} {s : H.Pt}
    {a : MarkedRay U e s.toRingHom} (M : F.Lift X R a) (laws : Laws n)

local notation "ψ" => algebraMap ℚ ℚ_[2]
local notation "φ" => algebraMap ℚ ℂ

include laws

theorem Lift.onto : Function.Surjective M.project.mulVec :=
  (laws.hom_turn F.D F.L F.sd F.sl F.basis F.ne F.fix F.step F.g (change M.B M.C)).2.1

/-- The period limit is independent of the incoming ray. -/
theorem Lift.cmp :
    Tendsto (fun i => M.project.map φ * ((block X R).P (a.lift i)).val)
      (𝓝[>] 0) (𝓝 F.value) := by
  have h := laws.ray_comparison ((F.D.val - 1).map φ) ((F.L.val - 1).map φ)
    (by rw [← Matrix.map_mul, ← pow_two, F.sd, Matrix.map_zero _ (map_zero φ)])
    (by rw [← Matrix.map_mul, ← pow_two, F.sl, Matrix.map_zero _ (map_zero φ)])
    (F.Q.map φ) F.kill_complex (GeneralLinearGroup.map φ M.B) (GeneralLinearGroup.map φ M.C)
    (fun i => X.P (a.lift i)) (fun i => R.P (a.lift i)) M.u M.v M.z M.z
    M.left M.right M.limU M.limV F.V.isUnit (d := 0)
      (by simp only [sub_self]; exact tendsto_const_nhds)
  simp only [zero_smul, add_zero, Matrix.one_mul, ← Matrix.coe_units_inv] at h
  exact h.congr (fun i => (M.complex i).symm)

/-- In the corrected marking the inverse exponential acts on every
rational representative of arithmetic inertia. -/
theorem Lift.signed (T : Matrix (n × Fin 2) (n × Fin 2) ℚ)
    (ht : ((block X R).tr _ _ a.inertia).val = T.map ψ) :
    (change M.B M.C).val * T = F.back * (change M.B M.C).val := by
  have fwd := (laws.hom_turn F.D F.L F.sd F.sl F.basis F.ne F.fix F.step F.g
    (change M.B M.C)).1
  exact (laws.tensor_inertia a X.toArithmeticSystem R.toArithmeticSystem F.D M.B F.L M.C
    M.plane M.legendre F.N F.cube fwd).2.2 T ht

/-- The projected turn and its weight inequality in the target marking. -/
theorem Lift.turn (T : Matrix (n × Fin 2) (n × Fin 2) ℚ)
    (ht : ((block X R).tr _ _ a.inertia).val = T.map ψ) :
    M.project * T = M.project ∧ ∀ r : ℕ,
      (LinearMap.ker ((T.map φ - 1) ^ r).mulVecLin).map (M.project.map φ).mulVecLin ≤
        (LimitWeight.weight ((F.D.val - 1).map φ).mulVecLin ((r : ℤ) - 1)).map
          (F.g.val.map φ).mulVecLin :=
  laws.ray_turn _ _ F.sd F.basis F.ne F.fix F.step F.g.val (change M.B M.C).val T
    (neg_ne_zero.mpr one_ne_zero) (M.signed laws T ht)

end SectionConjecture.LogBound.PlaneAnchor.LinkFrame
