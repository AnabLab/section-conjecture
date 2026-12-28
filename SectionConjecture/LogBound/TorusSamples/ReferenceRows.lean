import SectionConjecture.LogBound.JointPlan.Centres.RetainedReference
import SectionConjecture.LogBound.JointPlan.Centres.RetainedLocations
import SectionConjecture.LogBound.TorusSamples.ReservedGeometry

/-!
# The retained rows before marking

Trrank 7–38, 235–268. Record the chart and output labels independently
of the path marking. The actual reference comes from a representative
of the given family. There is no need to choose markings at bad indices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSamples.Reserved

noncomputable section

open Filter OAI.NumberTheory.Transcendence.Groups JointPlan.Centres

variable {S : MarkedWires.Shape} {h R : ℕ} {v : Place}

/-- The part of the lift that is independent of its path markings. -/
structure Row (S : MarkedWires.Shape) (h R : ℕ) (v : Place) where
  chart : LiftChart S h R v
  outputVariables : FI
  outputCoordinates : (chart.pointVariables.α ⊕ Unit) ↪ outputVariables.α
  outputColumns : S.output.α ≃ {m : outputVariables.α →₀ ℕ // m.degree < 2 * R - 1}

/-- Supply the periods and torsion relation of one representative. -/
def Row.mark (a : Row S h R v) (e : Even h) (p : Paths h) : LiftGeometry S e R v where
  chart := a.chart
  marking := p.marking e
  outputVariables := a.outputVariables
  outputCoordinates := a.outputCoordinates
  outputColumns := a.outputColumns

/-- Marking leaves the entire underlying chart unchanged. -/
theorem Row.mark_chart (a : Row S h R v) (e : Even h) (p : Paths h) :
    (a.mark e p).chart = a.chart := rfl

/-- The supplied paths give the two period markings. -/
theorem Row.mark_marking (a : Row S h R v) (e : Even h) (p : Paths h) :
    (a.mark e p).marking = p.marking e := rfl

variable {Γ : ℕ → Type} {ok : ℕ → Prop} {V : ℕ → Place}
    {B : Scales.Band} {u : ℕ → ℝ}
    (d : ℕ) (e : Even h) (L : Ultrafilter ℕ) (hok : ∀ᶠ i in L.toFilter, ok i)
    (row : ∀ i, ok i → Row S h R (V i)) (m : ℕ)
    (hm : ∀ i hi, Nat.card (row i hi).chart.pointVariables.α = m)
    (hΓ : ∀ i, ok i → Nonempty (Γ i)) (path : ∀ i, ok i → Γ i → Paths h)

include hok hm hΓ in
/-- A single comparison works for every marking at the retained indices. -/
theorem Row.reference :
    HasReference d (fun i hi x => (row i hi).mark e (path i hi x)) L :=
  exists_retained_reference d L ok hok Γ hΓ V
    (fun i hi x => (row i hi).mark e (path i hi x)) m
    (fun i hi _ => by rw [mark_chart]; exact hm i hi)
    (fun _ _ _ _ => by rw [mark_chart, mark_chart])
    (fun i hi y j hj => by rw [mark_marking]; exact (path i hi y).arc_zero e j hj)

attribute [local instance] Place.field

include hok hm hΓ in
/-- Keep the place, the ordinary estimate and the two locations for all
branches. Only the path data and branch choices depend on the lift. -/
theorem Row.locations (hR : 0 < R) (ho : ∀ i hi, (row i hi).chart.ReadOrdinary B (u i)) :
    let g := fun i hi x => (row i hi).mark e (path i hi x)
    ∃ i hi x, let b := g i hi x
      (b.initial d).omitted = 0 ∧
      ∀ᶠ j in L.toFilter, ∀ hj y,
        let z := g j hj y
        ∃ (r : b.chart.SameRanks z.chart) (h : z.omitted d = b.omitted d),
          let A := b.data z d 0 0 0 0 0 r h hR
          A.jets.atPlace (V j) ∧
          OrdinaryAt B (u j) R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding ∧
          ∀ {a : ℕ} {θ t : ℂ}, 0 < a → θ ≠ 0 → t ≠ 0 → ∀ l : (row j hj).chart.Branches,
            l.Realized b z d r h hR a θ t :=
  retained_locations d _ L hR (Row.reference d e L hok row m hm hΓ path)
    (Eventually.of_forall fun i hi _ => ho i hi)

end
end SectionConjecture.LogBound.TorusSamples.Reserved
