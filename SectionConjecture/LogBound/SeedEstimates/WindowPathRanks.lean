import SectionConjecture.LogBound.JointPlan.Centres.ShiftedMovingRead
import SectionConjecture.LogBound.SeedEstimates.WindowBlocks

/-!
# The kernel ranks are unchanged by local paths

The substitution on the quotient extends by the identity on the
forgotten columns. Thus the preimages of the two flags on these columns
are unchanged at every step, even for different substitutions at two
different marked points.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid ValuedLattice
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows Matrix
open MarkedSystems FormalFlags FlagInterpolation MarkedWires
open JointPlan.Centres JointPlan.Centres.Restriction JointPlan.Centres.WireSide
open MeasuredFlags
open scoped Alphabet

namespace JointPlan.Centres.WireSide

variable {W : FI} {h d R : ℕ} {band : CentralBand}
    (c : WireSide W h d R band) (T : GL (Request h d) ℤ)

theorem pathChange_kernelRank (U : Tape ℂ W.α) (r : ℤ) :
    c.kernelRank (push (c.basis.pathGL T).val U) r = c.kernelRank U r := by
  unfold kernelRank
  apply congrArg (fun V : Submodule ℂ (c.source.forgotten.α → ℂ) => Module.finrank ℂ V)
  apply Submodule.ext
  intro z
  change c.basis.movingVector z 0 0 ∈ push (c.basis.pathGL T).val U r ↔
    c.basis.movingVector z 0 0 ∈ U r
  rw [Restriction.Basis.path_push_iff, Restriction.Basis.pathGL_inv,
    Restriction.Basis.pathGL, Restriction.Basis.pathChange_vector, mulVec_zero]

end JointPlan.Centres.WireSide

namespace SeedEstimates.CircleSeed.GeometricTree.Bare.Window

variable {S P ι : Type} [CommRing S] [Tangent.Current] [Finite ι]
    {D : Bare S P ι} {d : Plan D.φ D.root.n D.root.shot D.root.flag}
    {wb wa : D.Window d} {pb pa : P} {h t R : ℕ}
    {band : CentralBand} {c : WireSide D.root.n h t R band}

/-- The two windows can be rebased independently at each representative. -/
theorem KernelRanks.local_paths (ranks : KernelRanks c wb wa pb pa)
    (T U : GL (Request h t) ℤ) :
    KernelRanks c (wb.rebase (c.basis.pathGL T)) (wa.rebase (c.basis.pathGL U)) pb pa := by
  constructor
  · intro r
    simp only [rebase, Units.val_mul, Matrix.mul_assoc, push_mul (c.basis.pathGL T).val,
      push_mul (c.basis.pathGL U).val, pathChange_kernelRank]
    exact ranks.active r
  · intro r
    simp only [rebase, Units.val_mul, push_mul (c.basis.pathGL T).val,
      push_mul (c.basis.pathGL U).val, pathChange_kernelRank]
    exact ranks.dormant r

theorem KernelRanks.arc_path (ranks : KernelRanks c wb wa pb pa)
    (T : GL (Request h t) ℤ) :
    KernelRanks c wb (wa.rebase (c.basis.pathGL T)) pb pa := by
  constructor
  · intro r
    change _ = c.kernelRank (push ((c.basis.pathGL T).val * wa.b.val *
      (D.root.shot pa).P.val) (D.atZero pa)) r
    rw [Matrix.mul_assoc, push_mul (c.basis.pathGL T).val, pathChange_kernelRank]
    exact ranks.active r
  · intro r
    change _ = c.kernelRank (push ((c.basis.pathGL T).val * wa.b.val)
      (quiescent (D.root.shot pa).H)) r
    rw [push_mul (c.basis.pathGL T).val, pathChange_kernelRank]
    exact ranks.dormant r

end SeedEstimates.CircleSeed.GeometricTree.Bare.Window
end SectionConjecture.LogBound
