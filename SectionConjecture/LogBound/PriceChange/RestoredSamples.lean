import SectionConjecture.LogBound.PriceChange.OuterRoom

/-!
# Outer comparison using the full product at the lift

Trcal 114–189 and 449–495, trwindow 118–133. Evaluate the split
error on the scalar register and the final error on the full product.
Use a single root-scale allowance for the two different registers.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange

open OAI.Analysis OAI.NumberTheory.Transcendence
open Schanuel Growth MovingFlags PeriodBounds HodgeBounds HodgeBounds.DiagramBounds
open HodgeBounds.FourierGates Construction BoundaryCosts ProductDisks ShiftedLattice Leakage
open Filter Circuit CAT Presentation Matrix PadicSchanuel Polylogarithm FourierFrames ScalarSteps
open TorusPaths TorusActions TorusCovariance RecoveryOrders
open TerminalBudget.Schedule
open OAI.AlgebraicGeometry.ZilberPink.Grid
open scoped Alphabet Topology

attribute [local instance] binaryDigit registerAlphabet

variable [Schanuel.StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
    {K : LogScale B.U} {N R : ℕ} (fit : MatrixModels.Fits B K N R)
    {X Y Z W : ι → Type} [∀ i, Schanuel.Alphabet (X i)] [∀ i, AddCommGroup (X i)]
    [∀ i, Schanuel.Alphabet (Y i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Schanuel.Alphabet (Z i)] [∀ i, AddCommGroup (Z i)]
    [∀ i, Schanuel.Alphabet (W i)] [∀ i, AddCommGroup (W i)]
    {u : StateFamily B X} {y : StateFamily B W} {x v : StateFamily B Y} {z : StateFamily B Z}
    {U : LimitState B X} {S : LimitState B W} {A V : LimitState B Y} {T : LimitState B Z}

omit [Schanuel.StateSpace.Facts] [∀ i, Schanuel.Alphabet (X i)]
    [∀ i, Schanuel.Alphabet (Y i)] [∀ i, Schanuel.Alphabet (W i)] in
private theorem run_one_side (f : ∀ i, Y i ≃+ W i) (i : ι) (u : B.arena i (X i))
    (v : B.arena i (Y i)) :
    run ((AddEquiv.refl (X i)).prodCongr (f i)).toEquiv (u ⊠ v) =
      u ⊠ run (f i).toEquiv v := by
  change run ((idG : X i ⇝ X i) ⨷ (f i).toEquiv) (u ⊠ v) = _
  rw [run_par, run_id]

include fit in
/-- The measured full reading, after translating to the same band,
controls the restored product even when its moving part is free. -/
theorem eventually_restored_room
    (hy : y.Represents S) (hx : x.Represents A) (hu : u.Represents U)
    (hv : v.Represents V) (hz : z.Represents T)
    (f : ∀ i, Y i ≃+ W i) (e : ∀ i, Z i ≃+ X i × W i) {budget : ℝ}
    (room : (LimitState.relabel (fun i => (f i).toEquiv) A).distRoot S +
        (LimitState.relabel (fun i => (e i).toEquiv) (T.shift (-ScaleCap.l))).distRoot
          (LimitState.relabel (fun i => ((AddEquiv.refl (X i)).prodCongr (f i)).toEquiv)
            (U.pack V)) <
      algebraMap ℝ _ (budget * ScaleCap.width)) :
    ∀ᶠ i in B.U, (dist (y i) (run (f i).toEquiv (x i)) +
        dist (Link.restore (A := binaryArena (B.arena i)) (e i) (u i)
          (run (f i).toEquiv (v i))) (z i)) /
          (ScaleCap.width * √(Real.log (K.height i))) < budget := by
  have he : B.QuasiAdditiveEquiv (fun i => (e i).toEquiv) := .addEquiv e
  have hf : B.QuasiAdditiveEquiv (fun i => (f i).toEquiv) := .addEquiv f
  let pair := fun i => ((AddEquiv.refl (X i)).prodCongr (f i)).toEquiv
  have hp : B.QuasiAdditiveEquiv pair :=
    .addEquiv fun i => (AddEquiv.refl (X i)).prodCongr (f i)
  let d (i : ι) := dist (run (e i).toEquiv
    ((binaryArena (B.arena i)).shift (z i) (-ScaleCap.l))) (run (pair i) (u i ⊠ v i))
  have last : B.root.eval d =
      (LimitState.relabel (fun i => (e i).toEquiv) (T.shift (-ScaleCap.l))).distRoot
        (LimitState.relabel pair (U.pack V)) :=
    StateFamily.distRoot_eq_of_sq_eq ((hz.shift (-ScaleCap.l)).sq_two_run he (hu.pack hv) hp)
  let first := fun i => dist (run (f i).toEquiv (x i)) (y i)
  have init : B.root.eval first = (LimitState.relabel (fun i => (f i).toEquiv) A).distRoot S :=
    StateFamily.distRoot_eq_of_sq_eq (hx.sq_run_eq hf hy)
  let total (i : ι) := first i + d i
  have bound : B.root.eval total < algebraMap ℝ _ (budget * ScaleCap.width) := by
    change B.root.eval (fun i => first i + d i) < _
    rw [Scale.eval_add, last, init]
    exact room
  have nn : 0 ≤ B.root.eval total := B.root.eval_nonneg (.of_forall fun _ =>
    add_nonneg dist_nonneg dist_nonneg)
  obtain ⟨r, _, value⟩ := B.root.read_nonneg nn bound.le
  have hr : r < budget * ScaleCap.width :=
    (algebraMap_strictMono _).lt_iff_lt.mp (value.symm.trans_lt bound)
  filter_upwards [(B.root.eval_tendsto_iff.mp value).eventually (gt_mem_nhds hr)] with i hi
  have hw : 0 < ScaleCap.width := by rw [rig_width]; norm_num
  rw [Link.dist_restore, dist_comm (y i), ← run_one_side f i, dist_comm (run _ (u i ⊠ v i)),
    mul_comm ScaleCap.width, ← div_div, div_lt_iff₀ hw]
  change total i / √(Real.log (K.height i)) < budget * ScaleCap.width
  change √(B.weight i) * total i < budget * ScaleCap.width at hi
  simpa only [fit.weight_eq, Real.sqrt_inv, inv_mul_eq_div] using hi

end SectionConjecture.LogBound.PriceChange
