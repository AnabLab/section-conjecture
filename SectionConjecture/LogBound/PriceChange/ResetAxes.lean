import SectionConjecture.LogBound.PriceChange.PhysicalReset

/-!
# The joint axes of the H reset

Trmark 306–319. The scalar endpoint in the internal link is taken
in one fixed chart. Its payment is independent of this identity.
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

variable {Z : Systems} {h d : ℕ} {Ω U V : Type} [AddCommGroup U] [AddCommGroup V]

/-- The joint link uses the same regrouping of the original alphabet.
The output change removes exactly the internal moving chart. -/
theorem output_joint {K : Region} {D : Ingress Z K h d}
    (m : MarkedFibre D Ω) (ω : Ω) (e f : CTag Z.moving.α K ≃+ U)
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (p : X ≃+ CTag Z.moving.α K × Y) (g : Y ≃+ V) :
    (p.trans (((m.moving ω).trans e).prodCongr g)).toEquiv.trans
      ((m.output ω e f).toEquiv.prodCongr (Equiv.refl V)) =
    (p.trans (f.prodCongr g)).toEquiv := by
  let E := (m.moving ω).trans e
  apply Equiv.ext
  intro x
  change (f (E.symm (E (p x).1)), g (p x).2) = (f (p x).1, g (p x).2)
  rw [E.symm_apply_apply]

variable {S : Flags.Survey} {sch : S.Schedule}
    (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (i : ℕ)
    (F : Display Z.shape) (B : LongBlocks Z) {D : Ingress Z (a.band (sch.scale i)) h d}
    (m : MarkedFibre D Ω) (ω : Ω)
    (e f : CTag Z.moving.α (a.band (sch.scale i)) ≃+ U)
    (g : CTag (scalar Z).α (a.band (sch.scale i)) ≃+ V)

/-- The axis equality for the target supplied to `Paired.linkAt`.
The final identification is independent of the internal marking,
the display, and the moving and scalar points. -/
theorem output_targets :
    (targets a s Q P W u σ i F B ((m.moving ω).trans e) g).e.toEquiv.trans
      ((m.output ω e f).toEquiv.prodCongr (Equiv.refl V)) =
    ((activeEquiv Z (a.labels s sch.scale) i).trans (f.prodCongr g)).toEquiv :=
  m.output_joint ω e f (activeEquiv Z (a.labels s sch.scale) i) g

end SectionConjecture.LogBound.JointPlan.Centres.MarkedFibre
end
