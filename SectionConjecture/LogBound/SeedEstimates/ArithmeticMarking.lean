import SectionConjecture.LogBound.MarkedCharts.StableFrame
import SectionConjecture.LogBound.PeriodFlags.JetIntegral
import SectionConjecture.LogBound.SeedEstimates.DyadicRead
import SectionConjecture.LogBound.SeedEstimates.MarkedJet

/-!
# Arithmetic markings of the specialized jet restriction

For #2720, trmark 7–31, 340–346. Choose one full rational frame on
the ordered source. The target stays in the prescribed coordinates.
At the end of the file the same clearing gives both the marked jet
restriction and the actions on its adjusted lattice at every level.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix TensorProduct Transport

namespace RationalRead

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The integral lattice with the given rational columns. -/
def fromFrame (b : GL W ℚ) : (W → ℤ) →ₗ[ℤ] (W → ℚ) :=
  (b.val.mulVecLin.restrictScalars ℤ).comp (includeZ W)

theorem fromFrame_injective (b : GL W ℚ) : Function.Injective (fromFrame b) := by
  intro x y e
  apply RationalRead.injective W
  apply (GeneralLinearGroup.toLin b).toLinearEquiv.injective
  exact e

theorem fromFrame_full (b : GL W ℚ) : Submodule.span ℚ (Set.range (fromFrame b)) = ⊤ := by
  let e := (GeneralLinearGroup.toLin b).toLinearEquiv
  let a := (Pi.basisFun ℚ W).map e
  apply top_unique
  rw [← a.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  refine ⟨Pi.single j 1, ?_⟩
  change e (includeZ W (Pi.single j 1)) = e (Pi.basisFun ℚ W j)
  apply congrArg e
  rw [Pi.basisFun_apply]
  funext k
  change (((Pi.single j 1 : W → ℤ) k : ℤ) : ℚ) = _
  by_cases hk : k = j <;> simp [hk]

private theorem dyadic_fromFrame (b : GL W ℚ) (x : ℤ_[2] ⊗[ℤ] (W → ℤ)) :
    dyadicFrame (fromFrame b) x =
      b.val.map (algebraMap ℚ ℚ_[2]) *ᵥ dyadicFrame (includeZ W) x := by
  let σ := algebraMap ℚ ℚ_[2]
  let f := ((b.val.map σ).mulVecLin.restrictScalars ℤ_[2]).comp (dyadicFrame (includeZ W))
  have eq : dyadicFrame (fromFrame b) = f := by
    apply (LinearMap.liftBaseChangeEquiv ℤ_[2]).symm.injective
    apply LinearMap.ext
    intro z
    change dyadicFrame (fromFrame b) (1 ⊗ₜ z) =
      b.val.map σ *ᵥ dyadicFrame (includeZ W) (1 ⊗ₜ z)
    rw [dyadicFrame, dyadicFrame, LinearMap.liftBaseChange_one_tmul,
      LinearMap.liftBaseChange_one_tmul]
    exact funext (σ.map_mulVec b.val (includeZ W z))
  exact LinearMap.congr_fun eq x

theorem fromFrame_transport {b : GL W ℚ} {g : GL W ℤ_[2]} {t : GL W ℚ_[2]}
    (h : GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) b *
        GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) g =
      t * GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) b)
    (x : ℤ_[2] ⊗[ℤ] (W → ℤ)) :
    dyadicFrame (fromFrame b) (onCompletion g x) = t.val *ᵥ dyadicFrame (fromFrame b) x := by
  rw [dyadic_fromFrame, frame_onCompletion, dyadic_fromFrame, mulVec_mulVec, mulVec_mulVec]
  exact congrArg (fun z : GL W ℚ_[2] => z.val *ᵥ dyadicFrame (includeZ W) x) h

theorem onCompletion_one (x : ℤ_[2] ⊗[ℤ] (W → ℤ)) :
    onCompletion (1 : GL W ℤ_[2]) x = x := by
  let b := piScalarRight ℤ ℤ_[2] ℤ_[2] W
  change b.symm ((1 : Matrix W W ℤ_[2]) *ᵥ b x) = x
  rw [Matrix.one_mulVec, b.symm_apply_apply]

theorem onCompletion_mul (g k : GL W ℤ_[2]) (x : ℤ_[2] ⊗[ℤ] (W → ℤ)) :
    onCompletion (g * k) x = onCompletion g (onCompletion k x) := by
  let b := piScalarRight ℤ ℤ_[2] ℤ_[2] W
  change b.symm ((g.val * k.val) *ᵥ b x) =
    b.symm (g.val *ᵥ b (b.symm (k.val *ᵥ b x)))
  rw [b.apply_symm_apply, mulVec_mulVec]

end RationalRead

namespace RationalRead

open Module JointPlan.Centres.ClearedLattice

/-- The original dyadic coordinates of the completion. -/
def standardFrame (W : Type) [Fintype W] [DecidableEq W] :
    Basis W ℤ_[2] (ℤ_[2] ⊗[ℤ] (W → ℤ)) :=
  (Pi.basisFun ℤ_[2] W).map (piScalarRight ℤ ℤ_[2] ℤ_[2] W).symm

theorem frameGL_onCompletion {W : Type} [Fintype W] [DecidableEq W] (g : GL W ℤ_[2]) :
    frameGL (standardFrame W) (standardFrame W) (onCompletion g) = g := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change LinearMap.toMatrix (standardFrame W) (standardFrame W)
    (onCompletion g).toLinearMap i j = g.val i j
  rw [LinearMap.toMatrix_apply, standardFrame, Basis.map_apply, Basis.map_repr,
    LinearEquiv.trans_apply, Pi.basisFun_repr]
  let b := piScalarRight ℤ ℤ_[2] ℤ_[2] W
  change b (b.symm (g.val *ᵥ b (b.symm (Pi.basisFun ℤ_[2] W j)))) i = g.val i j
  rw [b.apply_symm_apply, b.apply_symm_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
  rfl

end RationalRead

attribute [local instance] Clarity.holds

namespace CentralPlan

open RationalRead JointPlan.Centres.ClearedLattice

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {I : Type} [DecidableEq I] [Fintype I]
    {X : Panel 2 D.1 I} {F : ModuleFlag K I} {s : LivePlan ok D}

/-- One rational frame and one clearing, with the original input and output
actions on every arithmetic path. Restriction to any of the adjusted
lattices is then given by `CompletedRoute.adjust`. -/
structure ArithmeticMarking (h : CentralPlan ok D X F s) where
  frame : GL s.root.n.α ℚ
  clear : h.read.Cleared (fromFrame frame)
  input : ∀ (v w : D.1.Mark) (_ : D.1.Route (D.1.loc v) (D.1.loc w)), GL s.root.n.α ℤ_[2]
  square : ∀ v w r, GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) frame *
      GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (input v w r) =
    h.source.tr v w r * GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) frame
  output : X.toArithmeticSystem.Integral

/-- Integrality is only needed in the prescribed output coordinates.
The source lattice can be chosen on the existing desk. -/
theorem exists_arithmetic_marking (h : CentralPlan ok D X F s)
    (ht : X.toArithmeticSystem.Integral) : Nonempty h.ArithmeticMarking := by
  obtain ⟨b, hb⟩ := MarkedCharts.exists_stable_frame h.source.toArithmeticSystem
  obtain ⟨c⟩ := h.read.exists_cleared (fromFrame b)
  choose g hg using hb
  exact ⟨⟨b, c, g, hg, ht⟩⟩

namespace ArithmeticMarking

variable {h : CentralPlan ok D X F s} (a : h.ArithmeticMarking)

/-- Use the arithmetic route on the rational graph to restrict the actual
two actions. The output uses the original coordinates of the panel. -/
def act (v w : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w)) :
    CompletedRoute ℤ_[2] a.clear.equations.rangeRestrict a.clear.columns
      a.clear.equations.rangeRestrict a.clear.columns :=
  h.completedRoute a.clear v w r (onCompletion (a.input v w r))
    (onCompletion (a.output.trZ v w r)) (fromFrame_transport (a.square v w r))
    (fun y => by rw [frame_onCompletion, a.output.up_trZ])

theorem input_refl (v : D.1.Mark) : a.input v v (.refl _) = 1 := by
  apply ArithmeticSystem.Integral.up_injective
  apply mul_left_cancel (a := GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) a.frame)
  rw [a.square, ArithmeticSystem.tr_refl, map_one, mul_one, one_mul]

theorem input_trans (v w u : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w))
    (t : D.1.Route (D.1.loc w) (D.1.loc u)) :
    a.input v u (r.trans t) = a.input w u t * a.input v w r := by
  apply ArithmeticSystem.Integral.up_injective
  apply mul_left_cancel (a := GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) a.frame)
  rw [a.square, ArithmeticSystem.tr_trans _ _ w, map_mul, ← mul_assoc, a.square,
    mul_assoc, mul_assoc, a.square]

/-- Identity paths act trivially on the completed adjusted lattice. -/
theorem adjust_refl (v : D.1.Mark) (m n : ℕ) :
    (a.act v v (.refl _)).adjust m n = LinearEquiv.refl _ _ := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  change onCompletion (a.input v v (.refl _)) x.val = x.val
  rw [a.input_refl, onCompletion_one]

/-- Adjustment preserves the order of path composition for the very same
pair of integers, without any compatibility condition on a splitting. -/
theorem adjust_trans (v w u : D.1.Mark) (r : D.1.Route (D.1.loc v) (D.1.loc w))
    (t : D.1.Route (D.1.loc w) (D.1.loc u)) (m n : ℕ) :
    (a.act v u (r.trans t)).adjust m n =
      ((a.act v w r).adjust m n).trans ((a.act w u t).adjust m n) := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  change onCompletion (a.input v u (r.trans t)) x.val =
    onCompletion (a.input w u t) (onCompletion (a.input v w r) x.val)
  rw [a.input_trans, onCompletion_mul]

/-- Agreement of the original input matrices at the increased depth
gives agreement of the adjusted matrices in the selected frame. -/
theorem change_level {J : Type} [DecidableEq J] [Fintype J]
    (v w : D.1.Mark) (r t : D.1.Route (D.1.loc v) (D.1.loc w))
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (b : Module.Basis J ℤ_[2] ((JointPlan.Centres.ClearedLattice.model a.clear.equations.rangeRestrict
      (a.clear.columns.comp a.clear.equations.rangeRestrict.ker.subtype) m n).baseChange ℤ_[2]))
    (l : ℕ)
    (e : GeneralLinearGroup.map (PadicInt.toZModPow (l + (↑(m * n) : ℤ_[2]).valuation))
        (a.input v w r) =
      GeneralLinearGroup.map (PadicInt.toZModPow (l + (↑(m * n) : ℤ_[2]).valuation))
        (a.input v w t)) :
    GeneralLinearGroup.map (PadicInt.toZModPow l) (frameGL b b ((a.act v w r).adjust m n)) =
      GeneralLinearGroup.map (PadicInt.toZModPow l) (frameGL b b ((a.act v w t).adjust m n)) := by
  apply CompletedRoute.change_level (a.act v w r) (a.act v w t) hm hn
    (standardFrame _) (standardFrame _) b b l
  have eq (p : D.1.Route (D.1.loc v) (D.1.loc w)) :
      frameGL (standardFrame _) (standardFrame _) (a.act v w p).move = a.input v w p :=
    frameGL_onCompletion _
  rw [eq, eq, e]

end ArithmeticMarking
end CentralPlan

open JointPlan.Centres JointPlan.Centres.ClearedLattice Restriction.Basis
open PeriodFlags RationalRead

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {H : Hall} {h d R : ℕ} {A B : Panel 2 H (Unit ⊕ Fin h)}
    {y : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (y j)}
    {U : Panel 2 H (Request h d)} {V : Panel 2 H (Request h (R - 1))}
    {F : ModuleFlag K (PeriodFlags.Ix h d R)}

set_option maxHeartbeats 400000 in
/-- Choose the arithmetic marking before the two adjustment integers
and the adapted basis. The input frame, its full span, the clearing
and both integral actions are all constructed on the given desk. -/
theorem CentralPlan.exists_marked_jet (r : Pass D.1 H)
    (p : CentralPlan ok D ((jetSum (R := R) U V).pull r) F s)
    (ha : ∀ v k, (A.fiber v).W k = FlagInterpolation.std (-AbelianPanel.relativeWeight) (-k))
    (hb : CommonBoundary hz B) (hu : PolynomialPower A d U) (hv : PolynomialPower B (R - 1) V)
    (hl : Period.LevelFour (A.pull r).toArithmeticSystem) :
    ∃ M : p.ArithmeticMarking,
      let i := fromFrame M.frame
      let c := M.clear
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      let q := c.equations.rangeRestrict
      let N := ClearedLattice.model q (c.columns.comp q.ker.subtype) m n
      let L := (q.comp N.subtype).ker
      let A := fun t : ℝ =>
        (((s.root.weight (-⌊2 * (t - R)⌋)).restrictScalars ℤ).comap i).comap N.subtype
      ∃ (b : Module.Basis (Fin (Module.finrank ℤ N)) ℤ N)
        (w : Fin (Module.finrank ℤ N) → ℝ)
        (a : Restriction (FI.of (Fin (Module.finrank ℤ N))) h d R),
        let T : ℝ → Submodule ℤ (Fin (Module.finrank ℤ N) → ℤ) :=
          fun t => Submodule.pi {v | t < w v} ⊥
        (∀ j, ∃ z : ℤ, w j = R + (z : ℝ) / 2) ∧
        (∀ t, (A t).map b.equivFun.toLinearMap = T t) ∧
        a.U = L.map b.equivFun.toLinearMap ∧
        (∀ x : L, ∃ y : a.U, y.val = b.equivFun x.val ∧
          (m : ℤ) • a.read y = c.columns x.val.val) ∧
        (∀ t, ((T t).comap a.U.subtype).map a.read =
          Submodule.pi {z | t < movingWeight (R := R) z} ⊥) ∧
        (∀ t, Module.IsTorsionFree ℤ
          (((Fin (Module.finrank ℤ N) → ℤ) ⧸ a.U) ⧸ ((T t).map a.U.mkQ))) := by
  obtain ⟨M⟩ := p.exists_arithmetic_marking
    (jetSum_integral_of_level_four (R := R) r hl hb hu hv)
  exact ⟨M, CentralPlan.marked_jet r p ha hb hu hv s.root.n (fromFrame M.frame)
    (fromFrame_injective _) (fromFrame_full _) M.clear⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
