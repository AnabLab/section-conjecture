import SectionConjecture.LogBound.BoundaryCosts.Link
import SectionConjecture.LogBound.JointPlan.Centres.MovingReset
import SectionConjecture.LogBound.JointPlan.Centres.RegisteredTargets

/-!
# Restore the measured centre on the original product

Trcal 349–366. Restore the transported disk centre before measuring
its distance from the full product. This works with the posted
preparation of `BandCharts.of_reset` at every marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.MarkedFibre

open OAI.AlgebraicGeometry.ZilberPink Grid Transport
open OAI.NumberTheory.Transcendence PeriodBounds DigitWindows Groups
open Schanuel Schanuel.Circuit HodgeBounds
open Nonstandard ValuedLattice MarkedWires Active Realization MeasuredFlags
open ProbeProducts ScalarCopy ActiveRegister
open scoped Alphabet

attribute [local instance] Arena.Facts.holds StateSpace.CoreLaw.holds
  MarkedWires.Family.first MarkedWires.Family.second group

private theorem restore_both {A : Arena} {X U U' V V' : Type} [AddCommGroup X]
    [AddCommGroup U] [AddCommGroup U'] [AddCommGroup V] [AddCommGroup V']
    (e : X ≃+ U × V) (f : U ≃+ U') (g : V ≃+ V') (y : A U) (z : A V) :
    Link.restore (e.trans (f.prodCongr g)) (run f.toEquiv y) (run g.toEquiv z) =
      Link.restore e y z := by
  unfold Link.restore
  change A.shift (run (invG (f.toEquiv ⨷ g.toEquiv) ⨟ invG e.toEquiv)
    (run f.toEquiv y ⊠ run g.toEquiv z)) ScaleCap.l = _
  rw [run_seq, ← run_par, run_inv]
  rfl

variable {Z : Systems} {h d : ℕ} {Ω : Type}
  {V : Flags.Survey} {sch : V.Schedule}
  (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
  (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (i : ℕ)
  (D : Display Z.shape) (B : LongBlocks Z) {R : Ingress Z (a.band (sch.scale i)) h d}
  (m : MarkedFibre R Ω) (x : Smooth Z.moving.α)

local notation "K₀" => a.band (sch.scale i)

/-- Both the restored representative and the exact numerator of
Link.pair agree with their values in the transported chart. The full
product z need not be the split product. Placement may vary by mark. -/
theorem nominated_restore :
  ∀ (y : (Q.engine i).arena (bandWireAt (sch := sch) a s Z.moving i).X)
    (z : (Q.engine i).arena (wireAt a s sch.scale i).X) (ω : Ω)
    {U V' : Type} [AddCommGroup U] [AddCommGroup V']
    (eM : CTag Z.moving.α K₀ ≃+ U) (eA : CTag (scalar Z).α K₀ ≃+ V'),
    let t := targets a s Q P W u σ i D B (renameP K₀ x.moveZ⁻¹) (AddEquiv.refl _)
    let r := targets a s Q P W u σ i D B ((m.moving ω).trans eM)
      ((m.scalarChange ω).trans eA)
    let y' := run (m.placed ω x eM).toEquiv (run eM.toEquiv y)
    Link.restore r.e y' r.scalar = Link.restore t.e y t.scalar ∧
    dist (y' ⊠ r.scalar) (run r.e.toEquiv (((Q.engine i).arena).shift z (-ScaleCap.l))) =
      dist (y ⊠ t.scalar) (run t.e.toEquiv (((Q.engine i).arena).shift z (-ScaleCap.l))) := by
  intro y z ω U V' _ _ eM eA t r y'
  let f := (m.reset ω x).trans eM
  let g := (m.scalarChange ω).trans eA
  have hM : (renameP K₀ x.moveZ⁻¹).trans f = (m.moving ω).trans eM :=
    congrArg (fun l => l.trans eM) (m.reset_after ω x)
  have he : r.e = t.e.trans (f.prodCongr g) := by
    change (activeEquiv Z (a.labels s sch.scale) i).trans
      (((m.moving ω).trans eM).prodCongr g) = _
    rw [← hM]
    rfl
  have hy : y' = run f.toEquiv y := m.placed_run ω x eM y
  have hs : r.scalar = run g.toEquiv t.scalar := by
    dsimp only [r, t, ProbeProducts.targets, scalarTarget]
    exact (congrArg (run (X := (Q.engine i).arena) g.toEquiv) (run_id _)).symm
  have hr : Link.restore r.e y' r.scalar = Link.restore t.e y t.scalar := by
    rw [hy, hs, he]
    exact restore_both t.e f g y t.scalar
  refine ⟨hr, (Link.dist_restore r.e y' r.scalar z).symm.trans ?_⟩
  exact (congrArg (fun w => dist w z) hr).trans (Link.dist_restore t.e y t.scalar z)

end SectionConjecture.LogBound.JointPlan.Centres.MarkedFibre
end
