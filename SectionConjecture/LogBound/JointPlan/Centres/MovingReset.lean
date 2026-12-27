import SectionConjecture.LogBound.JointPlan.Centres.MovingRelabel
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Disk

/-!
# Reset a geometric disk to an arbitrary issued marking

Trwindow 92–116 and basischange. The integral comparison of the
geometric calculation is fixed on one subchart. An arbitrary entry of
the full level cover need not be its reduction. Put the disk, its
circle reading and its centre in the actual frame by one permutation
on the full band.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.JointPlan.Centres.MarkedFibre

open OAI.AlgebraicGeometry.ZilberPink Grid Transport
open OAI.NumberTheory.Transcendence PeriodBounds DigitWindows Groups
open Schanuel Schanuel.Circuit HodgeBounds
open Nonstandard ValuedLattice MarkedWires Active Realization MeasuredFlags
open ProbeProducts ScalarCopy
open scoped Alphabet

attribute [local instance] Arena.Facts.holds StateSpace.CoreLaw.holds
  MarkedWires.Family.first MarkedWires.Family.second group

variable {Z : Systems} {K : Region} {h d : ℕ}
  {R : Ingress Z K h d} {Ω : Type} (m : MarkedFibre R Ω) (ω : Ω)
  (x : Smooth Z.moving.α)

/-- From the geometric transport to a freely chosen entry in the
level fibre. This acts after the restriction to the whole band. -/
def reset : AddAut (CTag Z.moving.α K) :=
  (renameP K x.moveZ⁻¹).symm.trans (m.moving ω)

/-- The transported point always ends in the prescribed frame. -/
theorem reset_after :
    (renameP K x.moveZ⁻¹).trans (m.reset ω x) = m.moving ω := by
  apply AddEquiv.ext
  intro l
  simp only [reset, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]

/-- Identify the reset as the actual finite change between two
entries. Only the starting entry has to read the integral move. -/
theorem reset_of_level (v : Ω)
    (h : (primalFrame K m.base.moving)⁻¹ * primalFrame K (m.mark v).moving =
      reduceP K x.moveZ) :
    m.reset ω x = both ((m.mark v).raw (m.mark ω)) := by
  rw [reset, ← m.moving_of_level v x h]
  apply AddEquiv.ext
  intro l
  funext j
  change ((m.mark ω).raw m.base).symm
      (((m.mark v).raw m.base) (fun i => l (i, j.2))) j.1 =
    ((m.mark v).raw (m.mark ω)) (fun i => l (i, j.2)) j.1
  refine congrFun ?_ j.1
  apply ((m.mark ω).raw m.base).symm_apply_eq.mpr
  exact ((m.mark v).across (m.mark ω) m.base _).symm

/-- Reset on the final alphabet, with the chosen placement on both ends. -/
def placed {U : Type} [AddCommGroup U] (e : CTag Z.moving.α K ≃+ U) : AddAut U :=
  e.symm.trans ((m.reset ω x).trans e)

/-- On a disk already placed in the final alphabet, posting the
change has exactly the effect of resetting before placement. -/
theorem placed_run {A : Arena} {U : Type} [AddCommGroup U]
    (e : CTag Z.moving.α K ≃+ U) (z : A (CTag Z.moving.α K)) :
    run (m.placed ω x e).toEquiv (run e.toEquiv z) =
      run ((m.reset ω x).trans e).toEquiv z := by
  have he : e.toEquiv.trans (m.placed ω x e).toEquiv =
      ((m.reset ω x).trans e).toEquiv := by
    apply Equiv.ext
    intro l
    change e (m.reset ω x (e.symm (e l))) = _
    rw [e.symm_apply_apply]
    rfl
  rw [← run_seq]
  exact congrArg (fun t => run (X := A) t z) he

private theorem cancel {A : Arena} {I U : Type} [AddCommGroup I] [AddCommGroup U]
    (p r : AddAut I) (e : I ≃+ U) (z w : A I) :
    dist (run ((p.symm.trans r).trans e).toEquiv z) (run (r.trans e).toEquiv w) =
      dist z (run p.toEquiv w) := by
  have he : (r.trans e).toEquiv = p.toEquiv.trans ((p.symm.trans r).trans e).toEquiv := by
    apply Equiv.ext
    intro l
    change e (r l) = e (r (p.symm (p l)))
    rw [p.symm_apply_apply]
  rw [he]
  let t := ((p.symm.trans r).trans e).toEquiv
  change dist (run t z) (run (p.toEquiv ⨟ t) w) = _
  rw [run_seq, dist_run]

/-- Transfer the holomorphic disk with its original cap, circle
and deep centre, through the single change of labels on its page.
The sample identity is required only on the measured part of the circle. -/
theorem spec_run {A : Arena} {I U : Type} [AddCommGroup I] [AddCommGroup U]
    (e : I ≃+ U) {T k S C ε : ℝ} {sector : Set ℝ}
    {sample : ℂ → ℝ → A I} {prepared : ℂ → ℝ → A U} {y : ℂ → A I}
    (hd : SpecAt T k S C ε sample y sector)
    (hs : ∀ z, ‖z‖ = Real.exp (-S) → ∀ θ ∈ sector,
      prepared z θ = run e.toEquiv (sample z θ)) :
    SpecAt T k S C ε prepared (fun z => run e.toEquiv (y z)) sector where
  holo := hd.holo.map (PreservesInterpolation.wMap_run _)
  caps z hz := (hd.caps z hz).run e
  circle z hz θ ht := by rw [hs z hz θ ht, dist_run]; exact hd.circle z hz θ ht
  center z hz := by rw [dist_run]; exact hd.center z hz

variable {V : Flags.Survey} {sch : V.Schedule}
  (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
  (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (i : ℕ)
  (B : LongBlocks Z) {D : Ingress Z (a.band (sch.scale i)) h d}
  (m : MarkedFibre D Ω) (ω : Ω)

/-- The right side is independent of the issued marking. There is
no bound on the size of the change to that marking. -/
theorem reset_distance {U : Type} [AddCommGroup U]
    (e : CTag Z.moving.α (a.band (sch.scale i)) ≃+ U)
    (z : (Q.engine i).arena (bandWireAt (sch := sch) a s Z.moving i).X) :
    dist (run ((m.reset ω x).trans e).toEquiv z)
      (movingTarget a s Q P W u σ i B ((m.moving ω).trans e)) =
    dist z (movingTarget a s Q P W u σ i B
      (renameP ((a.labels s sch.scale).region i) x.moveZ⁻¹)) :=
  cancel (A := (Q.engine i).arena) (renameP (a.band (sch.scale i)) x.moveZ⁻¹)
    (m.moving ω) e z _

end SectionConjecture.LogBound.JointPlan.Centres.MarkedFibre
end
