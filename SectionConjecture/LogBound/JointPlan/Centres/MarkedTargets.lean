import SectionConjecture.LogBound.JointPlan.Centres.OriginalProducts
import SectionConjecture.LogBound.NominatedFrames.Readings

/-!
# The marked coordinates of an original full product

Trmark 7–31, 188–220. A tuple on the level cover marks all the
blocks simultaneously. The torus change used on the duplicate
columns is the change used to read the quotient. The two real parts
and the two scalar lists use the same changes on shared columns.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows PadicSchanuel
open Nonstandard Grid ValuedLattice MarkedWires NominatedFrames FlagChanges
open Active Realization MeasuredFlags ProbeProducts ActiveRegister
open scoped Alphabet Schanuel.Circuit

attribute [local instance] Arena.Facts.holds StateSpace.CoreLaw.holds
  MarkedWires.Family.first MarkedWires.Family.second

variable {Z : Systems} {K : Region} {h d : ℕ}

/-- Interpretation of the fixed diagram on a geometric fibre. The
two polynomial identities are tested in the markings supplied by
the fibre, before changing to the nominated chart. -/
structure MarkedFibre (R : Ingress Z K h d) (Ω : Type) where
  S : Polylogarithm.Shape
  J : Type
  dup : Z.duplicate.α ≃ J × S.Pin
  g : ℕ
  coords : S.Y ≃ Fin g
  A : Type
  [group : AddCommGroup A]
  Y : A
  y : S.Q → ℂˣ
  base : NominatedFrames.Chart Z K h S Y y
  mark : Ω → NominatedFrames.Chart Z K h S Y y
  other : Ω → Others Z.shape K

namespace MarkedFibre

attribute [local instance] group
variable {R : Ingress Z K h d} {Ω : Type} (m : MarkedFibre R Ω) (ω : Ω)

/-- Interpret the original wires in a single tuple from the cover. -/
def actual : Ingress Z K h d :=
  view m.dup R m.base (m.mark ω)

/-- The two formal polynomial readings, on this very tuple. -/
theorem reads : Reads m.dup R m.base (m.mark ω) m.coords (m.actual ω) :=
  readings m.dup R m.base (m.mark ω) m.coords

/-- Apply the same change on real and imaginary parts. -/
def both {I : Type} (e : AddAut (Columns I K)) : AddAut (CTag I K) where
  toFun x j := e (fun i => x (i, j.2)) j.1
  invFun x j := e.symm (fun i => x (i, j.2)) j.1
  left_inv x := funext fun j => congrFun (e.symm_apply_apply (fun i => x (i, j.2))) j.1
  right_inv x := funext fun j => congrFun (e.apply_symm_apply (fun i => x (i, j.2))) j.1
  map_add' x y := funext fun j =>
    congrFun (map_add e (fun i => x (i, j.2)) (fun i => y (i, j.2))) j.1

/-- From the nominated moving basis to the chosen one. -/
def moving : AddAut (CTag Z.moving.α K) :=
  both ((m.mark ω).raw m.base).symm

/-- From the nominated scalar basis to the chosen one. -/
def scalarChange : AddAut (CTag (scalar Z).α K) :=
  let t := TorusActions.copies m.S m.dup m.base.torus (m.mark ω).torus
  let b := (m.other ω).short
  let s := Z.shape.shortLabels K
  let c := s.symm.trans (b.trans s)
  let q := MarkedWires.Shape.combine K Z.duplicate.α Z.equations.α
  let l := MarkedWires.Shape.combine K (Z.duplicate.α ⊕ Z.equations.α) Z.shape.shared.α
  let p := MarkedWires.Shape.combine K ((Z.duplicate.α ⊕ Z.equations.α) ⊕ Z.shape.shared.α)
    Z.shape.shared.α
  let a := q.symm.trans ((t.prodCongr (m.other ω).eqs).trans q)
  let v := l.symm.trans ((a.prodCongr c).trans l)
  both (p.symm.trans ((v.prodCongr c).trans p))

end MarkedFibre

namespace FullLift

variable {V : Flags.Survey} {sch : V.Schedule}
    (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (p : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ)
    (i : ℕ) (D : Display Z.shape) (B : LongBlocks Z)
    {R : Ingress Z (a.band (sch.scale i)) h d} {Ω : Type}
    (m : MarkedFibre R Ω) (ω : Ω)

/-- The marked pair is obtained from the original capped product.
Its full inverse change, including the regrouping, returns exactly
the same shifted product for every tuple in the fibre. -/
theorem reset_product :
    let t := targets a s Q p W u σ i D B (m.moving ω) (m.scalarChange ω)
    let z := splitProduct a s Q p W u σ i D B
    Arena.Caps ScaleCap.l ScaleCap.u z ∧
    Schanuel.Circuit.run t.e.toEquiv ((Q.engine i).arena.shift z (-ScaleCap.l)) =
      t.moving ⊠ t.scalar ∧
    Schanuel.Circuit.run (Schanuel.Circuit.invG t.e.toEquiv) (t.moving ⊠ t.scalar) =
      (Q.engine i).arena.shift z (-ScaleCap.l) := by
  intro t z
  refine ⟨t.productCap, t.placed, ?_⟩
  rw [← t.placed, Schanuel.Circuit.run_inv]
  rfl

end FullLift
end SectionConjecture.LogBound.JointPlan.Centres
