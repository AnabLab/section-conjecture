import SectionConjecture.LogBound.SeedEstimates.BandAction

/-!
# Integral columns of the adjusted lattice

The marked input acts on the basis coordinates of the adjusted lattice.
The columns of its inclusion intertwine this action with the original
integral action. Composing with the fixed rational frame gives the
corresponding intertwiner with the source in its original coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix TensorProduct Transport JointPlan.Centres.ClearedLattice

namespace RationalRead

open Module

variable {W J : Type} {L : Submodule ℤ (W → ℤ)}

/-- The columns of the integral basis in the ambient standard coordinates. -/
def integralColumns (b : Basis J ℤ L) : Matrix W J ℤ :=
  Matrix.of fun i j => (b j).val i

variable [Fintype J] [DecidableEq J] (b : Basis J ℤ L)

theorem integralColumns_eq :
    integralColumns b = LinearMap.toMatrix' (L.subtype.comp b.equivFun.symm.toLinearMap) := by
  ext i j
  rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Basis.equivFun_symm_single]
  rfl

variable [Fintype W] [DecidableEq W]

/-- Extending the inclusion to the completion gives exactly the entrywise
image of the integral matrix. -/
theorem integralColumns_baseChange :
    LinearMap.toMatrix (standardFrame J) (standardFrame W)
      ((L.subtype.comp b.equivFun.symm.toLinearMap).baseChange ℤ_[2]) =
        (integralColumns b).map (algebraMap ℤ ℤ_[2]) := by
  rw [integralColumns_eq]
  ext i j
  simp only [LinearMap.toMatrix_apply, standardFrame, Basis.map_apply, Basis.map_repr,
    LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_repr, Pi.basisFun_apply,
    piScalarRight_symm_single, LinearMap.baseChange_tmul, piScalarRight_apply,
    piScalarRightHom_tmul, Matrix.map_apply, LinearMap.toMatrix'_apply]
  simp

end RationalRead

open RationalRead

attribute [local instance] Clarity.holds

namespace CentralPlan.ArithmeticMarking

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}
    {p : CentralPlan ok D X F s} (a : p.ArithmeticMarking)
    {J : Type} [Fintype J] [DecidableEq J] {m n : ℕ}
    (b : Module.Basis J ℤ (a.adjusted m n))

set_option maxHeartbeats 400000 in
/-- The inclusion of the adjusted lattice intertwines the two integral
transports. Invertibility over the integers is not required. -/
theorem integralColumns_square (v w : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w)) :
    (a.input v w r).val * (integralColumns b).map (algebraMap ℤ ℤ_[2]) =
      (integralColumns b).map (algebraMap ℤ ℤ_[2]) * (a.markedMatrix b v w r).val := by
  let i := (a.adjusted m n).subtype.comp b.equivFun.symm.toLinearMap
  let e := (a.act v w r).marked b.equivFun.symm
  have comm : (onCompletion (a.input v w r)).toLinearMap.comp (i.baseChange ℤ_[2]) =
      (i.baseChange ℤ_[2]).comp e.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact ((a.act v w r).marked_val b.equivFun.symm x).symm
  rw [← integralColumns_baseChange b, ← frameGL_onCompletion (a.input v w r)]
  let A := standardFrame s.root.n.α
  let B := standardFrame J
  change LinearMap.toMatrix A A (onCompletion (a.input v w r)).toLinearMap *
      LinearMap.toMatrix B A (i.baseChange ℤ_[2]) =
    LinearMap.toMatrix B A (i.baseChange ℤ_[2]) * LinearMap.toMatrix B B e.toLinearMap
  rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, comm]

/-- One rational matrix for every pair of marks and every route. -/
def rationalColumns : Matrix s.root.n.α J ℚ :=
  a.frame.val * (integralColumns b).map (algebraMap ℤ ℚ)

set_option maxHeartbeats 400000 in
theorem rationalColumns_square (v w : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w)) :
    (p.source.tr v w r).val * (a.rationalColumns b).map (algebraMap ℚ ℚ_[2]) =
      (a.rationalColumns b).map (algebraMap ℚ ℚ_[2]) *
        (a.markedMatrix b v w r).val.map (algebraMap ℤ_[2] ℚ_[2]) := by
  have sq : a.frame.val.map (algebraMap ℚ ℚ_[2]) *
        (a.input v w r).val.map (algebraMap ℤ_[2] ℚ_[2]) =
      (p.source.tr v w r).val * a.frame.val.map (algebraMap ℚ ℚ_[2]) :=
    congrArg Units.val (a.square v w r)
  have hs := congrArg (fun M => M.map (algebraMap ℤ_[2] ℚ_[2]))
    (a.integralColumns_square b v w r)
  rw [Matrix.map_mul, Matrix.map_mul] at hs
  have hi : ((integralColumns b).map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℚ_[2]) =
      ((integralColumns b).map (algebraMap ℤ ℤ_[2])).map (algebraMap ℤ_[2] ℚ_[2]) := by
    ext i j
    simp [Matrix.map_apply]
  unfold rationalColumns
  rw [Matrix.map_mul, hi, ← Matrix.mul_assoc, ← sq, Matrix.mul_assoc, hs, ← Matrix.mul_assoc]

end CentralPlan.ArithmeticMarking

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
