import SectionConjecture.LogBound.JointPlan.Centres.Pair
import SectionConjecture.LogBound.Division.Evaluation

/-!
# Ordinary jet charts at a lift

The polynomial rows in Lemma 12.2 (`lem:equations`) and the arc
substitution in Lemma 17.1 (`lem:table`) give the joint point and
time jets used to record the rank charges at a selected place.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence.Groups
open Equations.Jet

noncomputable section

attribute [local instance] Place.field

/-- The ordinary centre, equations and arc at one lift, with the change to
a smooth system in Lemma 12.2 (`lem:equations`). The centre and equation list
are fixed across jet orders, as is the formal arc used in Lemma 17.1
(`lem:table`). -/
structure LiftChart (S : MarkedWires.Shape) (h R : ℕ) (v : Place) where
  pointVariables : FI
  equationGenerators : FI
  torusAndLie : (Fin h ⊕ Fin h) ↪ pointVariables.α
  ordinary : pointVariables.α → v.K
  generators : equationGenerators.α → MvPolynomial pointVariables.α v.K
  vanish : ∀ j, MvPolynomial.aeval ordinary (generators j) = 0
  equationColumns : S.equations.α ≃ Labels pointVariables.α equationGenerators.α R
  inputColumns : S.inputs.α ≃ ScalarInputs pointVariables.α R
  displacement : pointVariables.α → PowerSeries ℂ
  displacement_zero : ∀ j, PowerSeries.constantCoeff (displacement j) = 0
  smoothVariables : FI
  smoothSystem : Equations.Relations.System ℂ smoothVariables.α h
  smoothCentre : smoothVariables.α → ℂ
  smoothAt : smoothSystem.At smoothCentre
  change : ∀ i : Fin R, Ambient.Change (i.val + 1) (v.embedding ∘ ordinary)
    (MvPolynomial.map v.embedding ∘ generators) smoothSystem smoothCentre

namespace LiftChart

variable {S : MarkedWires.Shape} {h d R : ℕ} {v : Place}

/-- The smooth slice of Lemma 17.1 (`lem:table`), using the Taylor rows
of the ordinary equations and the substitution of the formal arc. -/
def slices (a : LiftChart S h R v) (i : Fin R) : Ranks.Smooth h (i.val + 1) :=
  Ambient.smooth (JetArc.ofSeries i.val a.displacement a.displacement_zero).arc
    (a.change i) a.smoothAt i.isLt

/-- Identifications of the point and time jets for Lemma 17.1 (`lem:table`).
The common identification preserves the equation subspace, and the arc
identification commutes with substitution along the arc. -/
structure Coordinates (J K : ∀ i : Fin R, Ranks.Smooth h (i.val + 1)) where
  common : ∀ i, (J i).V ≃ₗ[ℂ] (K i).V
  commonPoint : ∀ i, (J i).point.map (common i).toLinearMap = (K i).point
  commonTime : ∀ i, (J i).time.map (common i).toLinearMap = (K i).time
  equations : ∀ i, (J i).eqs.map (common i).toLinearMap = (K i).eqs
  arc : ∀ i, (J i).V ≃ₗ[ℂ] (K i).V
  arcPoint : ∀ i, (J i).point.map (arc i).toLinearMap = (K i).point
  arcTime : ∀ i, (J i).time.map (arc i).toLinearMap = (K i).time
  substitute : ∀ (i : Fin R) (x : (J i).V),
    arc i ((J i).substitute x).val = ((K i).substitute (arc i x)).val

/-- Identity identifications for the smooth slices of Lemma 17.1. -/
def Coordinates.refl (J : ∀ i : Fin R, Ranks.Smooth h (i.val + 1)) : Coordinates J J where
  common i := LinearEquiv.refl ℂ (J i).V
  commonPoint _ := Submodule.map_id _
  commonTime _ := Submodule.map_id _
  equations _ := Submodule.map_id _
  arc i := LinearEquiv.refl ℂ (J i).V
  arcPoint _ := Submodule.map_id _
  arcTime _ := Submodule.map_id _
  substitute _ _ := rfl

/-- Read the jet data of Lemma 17.1 using compatible identifications
of a fixed Hodge family's jets with the slices at the lift. -/
def toJetDataOf (a : LiftChart S h R v) (H : Ranks.Hodge h d R)
    (e : Coordinates H.jets a.slices) : JetData S H where
  field := v.K
  baseField := v.field
  embedding := v.embedding
  pointVariables := a.pointVariables
  equationGenerators := a.equationGenerators
  torusAndLie := a.torusAndLie
  ordinary := a.ordinary
  generators := a.generators
  vanish := a.vanish
  equationColumns := a.equationColumns
  inputColumns := a.inputColumns
  displacement := a.displacement
  displacement_zero := a.displacement_zero
  commonCoordinates := e.common
  commonPoint := e.commonPoint
  commonTime := e.commonTime
  equations := e.equations
  arcCoordinates := e.arc
  arcPoint := e.arcPoint
  arcTime := e.arcTime
  substitute := e.substitute

/-- The jet data of Lemma 17.1 uses the field and the complex embedding
of the selected place, also when the Hodge jets are transported. -/
theorem atPlace_of (a : LiftChart S h R v) (H : Ranks.Hodge h d R)
    (e : Coordinates H.jets a.slices) : (a.toJetDataOf H e).atPlace v :=
  ⟨v.algebraic, rfl⟩

/-- Read the jet data of Lemma 17.1 when the Hodge family uses the
smooth slices of the chart itself. -/
def toJetData (a : LiftChart S h R v) (H : Ranks.Hodge h d R)
    (he : H.jets = a.slices) : JetData S H :=
  a.toJetDataOf H (he.symm ▸ Coordinates.refl a.slices)

/-- The chart's jet data of Lemma 17.1 is at the selected place. -/
theorem atPlace (a : LiftChart S h R v) (H : Ranks.Hodge h d R)
    (he : H.jets = a.slices) : (a.toJetData H he).atPlace v :=
  a.atPlace_of H _

/-- The Taylor rows of the ordinary equations in the point summand of
the smooth slice in Lemmas 12.2 and 17.1. -/
def eqSpace (a : LiftChart S h R v) (i : Fin R) :
    Submodule ℂ (Ambient.Space ℂ a.pointVariables.α (i.val + 1)) :=
  Ambient.span (i.val + 1) R (v.embedding ∘ a.ordinary)
    (MvPolynomial.map v.embedding ∘ a.generators)

/-- All equation rows of Lemma 12.2 vanish at the ordinary centre, so
their displacement jets have zero constant coefficient. -/
theorem eqSpace_le_ker (a : LiftChart S h R v) (i : Fin R) :
    a.eqSpace i ≤ LinearMap.ker (Ambient.constant a.pointVariables.α i.val).toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  refine LinearMap.mem_ker.mpr ?_
  change Ambient.constant _ i.val (Ambient.taylor (i.val + 1) (v.embedding ∘ a.ordinary)
    (equations R (MvPolynomial.map v.embedding ∘ a.generators) j)) = 0
  rw [Division.Evaluation.eval]
  apply equations_vanish
  intro l
  have he := Equations.Relations.System.evaluate v.embedding a.ordinary (a.generators l)
  simpa only [Algebra.algebraMap_self, RingHom.comp_id, Function.comp_apply, a.vanish,
    map_zero] using he

/-- The positive time coefficients of arc substitution in Lemma 17.1. -/
def subst (a : LiftChart S h R v) (i : Fin R) :
    Ambient.Space ℂ a.pointVariables.α (i.val + 1) →ₗ[ℂ] (Fin i.val → ℂ) :=
  (JetArc.ofSeries i.val a.displacement a.displacement_zero).arc.positive

/-- The constant point jet contributes no positive time coefficients
under the arc substitution of Lemma 17.1. -/
theorem subst_one (a : LiftChart S h R v) (i : Fin R) : a.subst i 1 = 0 :=
  (JetArc.ofSeries i.val a.displacement a.displacement_zero).arc.constants

end LiftChart

end

end SectionConjecture.LogBound.JointPlan.Centres
