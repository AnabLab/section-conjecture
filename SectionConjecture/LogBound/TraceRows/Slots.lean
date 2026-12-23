import SectionConjecture.LogBound.TraceRows.Labels
import SectionConjecture.LogBound.TraceRows.Angles
import SectionConjecture.LogBound.RowLaws.Parameters
import SectionConjecture.LogBound.RowLaws.Angles

/-!
# The distinguished ordinary slots for the perturbation

Lemma 22.4 and §23.8, item 4. Separate the g root slots
of the perturbation, leaving all other angles fixed.
-/

namespace SectionConjecture.LogBound.TraceRows

noncomputable section

open OAI.NumberTheory.Transcendence.VolumeComparison
open OAI.Analysis.Harmonic MeasureTheory JointPlan RowLaws
open scoped OAI.Analysis.Harmonic

open Flags.PhaseTests
variable {c : Parameters} {g : ℕ}

/-- A fixed partition of the ordinary slots. Use the last
summand for the perturbation and leave private angles separate. -/
structure Slots (c : Parameters) (g : ℕ) where
  rest : ℕ
  order : Fin rest ⊕ Fin g ≃ Fin c.ordinary

namespace Slots

variable (s : Slots c g)

/-- The coordinates held fixed in the trace calculation. -/
abbrev Other := UnitAddTorus (Fin s.rest) × UnitAddTorus (Fin c.privateDim)

/-- The unconditioned law on the remaining angles. -/
abbrev otherLaw : Measure s.Other := (law s.rest).prod (law c.privateDim)

/-- Reinsert the perturbation angles at the designated slots. -/
def insert (z : UnitAddTorus (Fin s.rest) × UnitAddTorus (Fin g)) :
    UnitAddTorus (Fin c.ordinary) :=
  MeasurableEquiv.piCongrLeft (fun _ => AddCircle (1 : ℝ)) s.order
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => AddCircle (1 : ℝ))).symm z)

/-- Reassembly does not change any coordinate of the perturbation. -/
theorem slot (z : UnitAddTorus (Fin s.rest) × UnitAddTorus (Fin g)) (i : Fin g) :
    s.insert z (s.order (.inr i)) = z.2 i := by
  rw [insert, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

/-- The remaining slots are constant along the inner integral. -/
theorem fixed (z : UnitAddTorus (Fin s.rest) × UnitAddTorus (Fin g)) (i : Fin s.rest) :
    s.insert z (s.order (.inl i)) = z.1 i := by
  rw [insert, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

/-- Reassembly gives the original product measure on ordinary slots. -/
theorem insert_law :
    MeasurePreserving s.insert ((law s.rest).prod (law g)) (law c.ordinary) :=
  (measurePreserving_piCongrLeft (fun _ => AddCircle.haarAddCircle) s.order).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ => AddCircle.haarAddCircle))

/-- Both products of angles in the original order. -/
def combine (z : s.Other × UnitAddTorus (Fin g)) :
    UnitAddTorus (Fin c.ordinary) × UnitAddTorus (Fin c.privateDim) :=
  (s.insert (z.1.1, z.2), z.1.2)

/-- The trace calculation uses the very same two products of
angles as the original complex row. -/
theorem combine_law :
    MeasurePreserving s.combine (s.otherLaw.prod (law g))
      ((law c.ordinary).prod (law c.privateDim)) := by
  have ha := (measurePreserving_prodAssoc (law s.rest) (law c.privateDim) (law g))
  have hb := ((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp ha
  have hc := (MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (law s.rest) (law g) (law c.privateDim))).comp hb
  exact (s.insert_law.prod (MeasurePreserving.id _)).comp hc

end Slots

/-- Projection from the common root cover on the slots
dedicated to the perturbation. -/
structure Winding (g : ℕ) where
  powers : Fin g → ℕ+
  shift : Fin g → Circle

namespace Winding

variable (w : Winding g)

/-- Use the same angular operation as on the complex rows. -/
def roots : Roots g g :=
  ⟨Function.Embedding.refl _, w.powers, fun _ => w.shift, measurable_const⟩

/-- Coordinates in radians of the actual perturbation. -/
def radians (z : UnitAddTorus (Fin g)) : Fin g → ℝ :=
  fun i => angle (w.shift i * ((z i).toCircle ^ (w.powers i : ℕ)))

/-- The chosen angular representatives give the exact values
used at the original slots of the marked tuple. -/
theorem original (s : Slots c g)
    (z : UnitAddTorus (Fin s.rest) × UnitAddTorus (Fin g)) (i : Fin g) :
    Circle.exp (w.radians z.2 i) =
      w.shift i * ((s.insert z (s.order (.inr i))).toCircle ^ (w.powers i : ℕ)) := by
  rw [s.slot]
  exact exp_angle _

/-- Under the original root law the real angles are uniform on
the angular cube used in the trace integral. -/
theorem radians_law : MeasurePreserving w.radians (law g) (Trace.angular g) := by
  let f (z : UnitAddTorus (Fin g)) := (w.roots.read (z, 1)).1
  have hm : Measurable f :=
    (w.roots.preserves.measurable.comp (measurable_id.prodMk measurable_const)).fst
  have h := (measurePreserving_fst (μ := hue (Fin g)) (ν := circleMeasure)).comp w.roots.preserves
  have hf : MeasurePreserving Prod.fst ((law g).prod circleMeasure) (law g) :=
    measurePreserving_fst
  refine (perturb g).comp (show MeasurePreserving f (law g) (hue (Fin g)) from ?_)
  refine ⟨hm, ?_⟩
  rw [← hf.map_eq, Measure.map_map hm hf.measurable]
  exact h.map_eq

/-- The uniform trace law applies separately for each fixed
enumeration, winding and shift. -/
theorem full {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Nonempty I] {m : ℕ} (e : I ≃ Trace.Index g m) :
    MeasurePreserving (Prod.map e w.radians) ((tags I).prod (law g)) (Trace.law g m) :=
  full_law e w.radians_law

end Winding

end
end SectionConjecture.LogBound.TraceRows
