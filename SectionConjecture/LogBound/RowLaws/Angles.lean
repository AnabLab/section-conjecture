import SectionConjecture.LogBound.JointPlan.Phases

/-!
# The two products of root circles in an arithmetic observation

Section 23.8, item 4. A fixed row uses distinct slots with
prescribed powers. Shifts on those slots can be chosen separately
for each row or marking.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open OAI.NumberTheory.Transcendence.VolumeComparison
open OAI.Analysis.Harmonic
open MeasureTheory Flags.PhaseTests JointPlan

variable {o d m : ℕ}

/-- Concatenate the ordinary and private coordinates without
changing their order inside the two lists. -/
def join (x : UnitAddTorus (Fin o) × UnitAddTorus (Fin d)) : UnitAddTorus (Fin (o+d)) :=
  MeasurableEquiv.piCongrLeft (fun _ => AddCircle (1 : ℝ)) finSumFinEquiv
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ => AddCircle (1 : ℝ))).symm x)

/-- The two independent products give the ordinary product on
the full list of coordinates. -/
theorem join_preserving : MeasurePreserving join ((law o).prod (law d)) (law (o+d)) :=
  (measurePreserving_piCongrLeft (fun _ => AddCircle.haarAddCircle) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ => AddCircle.haarAddCircle))

/-- A slot from the ordinary angles. -/
theorem join_left (x : UnitAddTorus (Fin o) × UnitAddTorus (Fin d)) (i : Fin o) :
    join x (finSumFinEquiv (.inl i)) = x.1 i := by
  rw [join, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

/-- A slot from the private angles. -/
theorem join_right (x : UnitAddTorus (Fin o) × UnitAddTorus (Fin d)) (i : Fin d) :
    join x (finSumFinEquiv (.inr i)) = x.2 i := by
  rw [join, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

/-- The slots, powers and shifts of one ordinary arithmetic
row, which may read from both kinds of angle. -/
structure Angles (o d m : ℕ) where
  slot : Fin m ↪ Fin (o+d)
  wind : Fin m → ℕ+
  shift : Fin m → Circle

namespace Angles

variable (a : Angles o d m)

/-- The shifts do not depend on any boundary angle. -/
def roots : Roots (o+d) m :=
  ⟨a.slot, a.wind, fun _ => a.shift, measurable_const⟩

/-- Read the arithmetic row without a boundary variable. -/
def read (x : UnitAddTorus (Fin o) × UnitAddTorus (Fin d)) : Fin m → Circle :=
  (a.roots.read (join x, 1)).1

/-- Each individual row has exactly Haar angular law. -/
theorem preserves : MeasurePreserving a.read ((law o).prod (law d)) (hue (Fin m)) := by
  let g (z : UnitAddTorus (Fin (o+d))) := (a.roots.read (z, 1)).1
  have hm : Measurable g :=
    (a.roots.preserves.measurable.comp (measurable_id.prodMk measurable_const)).fst
  have hp : MeasurePreserving g (law (o+d)) (hue (Fin m)) := by
    have hh := (measurePreserving_fst (μ := hue (Fin m)) (ν := circleMeasure)).comp
      a.roots.preserves
    have h : MeasurePreserving (g ∘ Prod.fst) ((law (o+d)).prod circleMeasure) (hue (Fin m)) :=
      hh
    have h₁ : MeasurePreserving Prod.fst ((law (o+d)).prod circleMeasure) (law (o+d)) :=
      measurePreserving_fst
    refine ⟨hm, ?_⟩
    rw [← h₁.map_eq, Measure.map_map hm h₁.measurable, h.map_eq]
  exact hp.comp join_preserving

variable {J : Type} [Fintype J] (e : Fin m ≃ J)

/-- Read at the labels of an individual presentation. -/
def tint : UnitAddTorus (Fin o) × UnitAddTorus (Fin d) → J → Circle :=
  MeasurableEquiv.piCongrLeft (fun _ => Circle) e ∘ a.read

omit [Fintype J] in
/-- At each label take the requested slot, power and phase. -/
theorem tint_apply (x : UnitAddTorus (Fin o) × UnitAddTorus (Fin d)) (i : Fin m) :
    a.tint e x (e i) = a.shift i * ((join x (a.slot i)).toCircle ^ (a.wind i : ℕ)) := by
  simp [tint, MeasurableEquiv.coe_piCongrLeft, read, Roots.read, roots]

/-- Relabelling does not affect the angle law. -/
theorem tint_preserving : MeasurePreserving (a.tint e) ((law o).prod (law d)) (hue J) :=
  (measurePreserving_piCongrLeft (fun _ => circleMeasure) e).comp a.preserves

end Angles

end
end SectionConjecture.LogBound.RowLaws
