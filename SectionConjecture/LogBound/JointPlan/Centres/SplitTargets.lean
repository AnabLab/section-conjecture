import SectionConjecture.LogBound.JointPlan.Centres.SplitLong

/-!
# Nominated targets of a split product

Use the same shift on both pages and the same two chart changes as for
the ordinary tensor identity. The scalar page includes the duplicate,
the equations and both copies of the shared columns. Its cap is independent
of any comparison between the initial and final scalar states.

See trmark 7–31, trrank 45–98 and trcal 114–128.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.ProbeProducts

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet Schanuel.Circuit
open Active Realization MeasuredFlags Centres MarkedWires ActiveRegister

attribute [local instance] Arena.Facts.holds StateSpace.CoreLaw.holds
  MarkedWires.Family.first MarkedWires.Family.second

variable {Z : Systems} {V : Flags.Survey} {sch : V.Schedule} {h d : ℕ}

/-- Both endpoints can be read in any fixed additive chart with the same shift. -/
theorem caps_shift_run {A : Arena} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃+ Y) {x : A X} (hx : Arena.Caps ScaleCap.l ScaleCap.u x) :
    Arena.Caps 0 ScaleCap.width (Schanuel.Circuit.run e.toEquiv (A.shift x (-ScaleCap.l))) := by
  simpa only [add_neg_cancel, Therm.width, sub_eq_add_neg] using (hx.shift (-ScaleCap.l)).run e

variable (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
  (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (i : ℕ)
  (D : Display Z.shape) (B : LongBlocks Z)
  {Y Y' : Type} [AddCommGroup Y] [AddCommGroup Y']
  (eM : (bandWireAt (sch := sch) a s Z.moving i).X ≃+ Y)
  (eA : (bandWireAt (sch := sch) a s (scalar Z) i).X ≃+ Y')

/-- The nominated moving point on the shifted band. -/
def movingTarget : (Q.engine i).arena Y :=
  Schanuel.Circuit.run eM.toEquiv ((Q.engine i).arena.shift
    (B.movingPoint (W i) P (u i) (σ i) ((a.labels s sch.scale).region i)) (-ScaleCap.l))

/-- The scalar endpoint uses both copies of the shared coordinates. -/
def scalarTarget : (Q.engine i).arena Y' :=
  let K := (a.labels s sch.scale).region i
  let v := stitchedScalar Z K (B.scalarPoint (W i) P (u i) (σ i) K)
    (shortPoint a s Q P W u σ i D)
  Schanuel.Circuit.run eA.toEquiv ((Q.engine i).arena.shift v (-ScaleCap.l))

/-- The shifted moving probe has the width of the original band. -/
theorem movingTarget_caps :
    Arena.Caps 0 ScaleCap.width (movingTarget a s Q P W u σ i B eM) := by
  apply caps_shift_run
  exact StateSpace.caps_restrict _ _

/-- The shifted scalar endpoint has the same width, after stitching the shared inputs. -/
theorem scalarTarget_caps :
    Arena.Caps 0 ScaleCap.width (scalarTarget a s Q P W u σ i D B eA) := by
  unfold scalarTarget stitchedScalar
  apply caps_shift_run
  apply Arena.Caps.run
  apply Arena.Caps.pack <;> exact StateSpace.caps_restrict _ _

/-- The assembled ordinary product already satisfies the original caps at every lift. -/
theorem splitProduct_caps :
    Arena.Caps ScaleCap.l ScaleCap.u (splitProduct a s Q P W u σ i D B) := by
  unfold splitProduct ProbePairing.product splitLong stitchedLong
  apply Arena.Caps.run
  apply Arena.Caps.pack
  · apply Arena.Caps.run
    apply Arena.Caps.run
    apply Arena.Caps.run
    apply Arena.Caps.pack <;> exact StateSpace.caps_restrict _ _
  · apply Arena.Caps.run
    exact StateSpace.caps_restrict _ _

/-- The targets are exactly the two pages of the shifted full product. -/
theorem run_splitProduct_targets :
    let e := (activeEquiv Z (a.labels s sch.scale) i).trans (eM.prodCongr eA)
    Schanuel.Circuit.run e.toEquiv
      ((Q.engine i).arena.shift (splitProduct a s Q P W u σ i D B) (-ScaleCap.l)) =
        movingTarget a s Q P W u σ i B eM ⊠ scalarTarget a s Q P W u σ i D B eA :=
  run_splitProduct a s Q P W u σ i D B (-ScaleCap.l) eM eA


/-- Keep the two chart changes on the same marked product, even when
changing from a grid presentation to the arithmetic presentation of its arena. -/
structure Targets (A : Arena) (X Y Y' : Type) [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Y'] where
  e : X ≃+ Y × Y'
  moving : A Y
  scalar : A Y'
  product : A X
  movingCap : Arena.Caps 0 ScaleCap.width moving
  scalarCap : Arena.Caps 0 ScaleCap.width scalar
  productCap : Arena.Caps ScaleCap.l ScaleCap.u product
  placed : Schanuel.Circuit.run e.toEquiv (A.shift product (-ScaleCap.l)) = moving ⊠ scalar

/-- Both points and their certificates on one supplied sheet. -/
def targets : Targets (Q.engine i).arena (wireAt a s sch.scale i).X Y Y' where
  e := (activeEquiv Z (a.labels s sch.scale) i).trans (eM.prodCongr eA)
  moving := movingTarget a s Q P W u σ i B eM
  scalar := scalarTarget a s Q P W u σ i D B eA
  product := splitProduct a s Q P W u σ i D B
  movingCap := movingTarget_caps a s Q P W u σ i B eM
  scalarCap := scalarTarget_caps a s Q P W u σ i D B eA
  productCap := splitProduct_caps a s Q P W u σ i D B
  placed := run_splitProduct_targets a s Q P W u σ i D B eM eA

end

end SectionConjecture.LogBound.JointPlan.ProbeProducts
