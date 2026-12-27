import SectionConjecture.LogBound.JointPlan.Centres.FixedReference
import SectionConjecture.LogBound.JointPlan.Centres.SampledLocations

/-!
# Both locations with the ranks of a fixed reference

Trrank 7–38, 235–268. The arithmetic and sampled times and the
integer used to clear the small columns are fixed at each index.
The two logarithms and inverse periods can use the markings at
each lift. Retain the ordinary readout at its original place.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Filter OAI.NumberTheory.Transcendence.Groups

variable {S : MarkedWires.Shape} {h R : ℕ} {e : Even h} {v w : Place}

/-- The logarithms and the arc point, with the displacement identity
in the slots of this lift. Only the arc branch has had its sampled
Lie value subtracted. -/
structure LiftChart.Branches (J : LiftChart S h R v) where
  point : J.pointVariables.α → ℂ
  log : Bool → Fin h → MvPowerSeries (Fin h) ℂ
  inverse : Bool → Matrix (Fin h) (Fin h) ℂ
  graph : ∀ j, MvPowerSeries.subst
      (fun i => J.displacement (J.torusAndLie (.inl i))) (log true j) =
      J.displacement (J.torusAndLie (.inr j))

variable (ref : LiftGeometry S e R v) (z : LiftGeometry S e R w) (d : ℕ)

/-- Read the logarithms at the transported chart without changing either
period matrix. In particular, the scales refer to the original column labels. -/
def LiftChart.Branches.Realized (b : z.chart.Branches)
    (r : ref.chart.SameRanks z.chart) (ho : z.omitted d = ref.omitted d)
    (hR : 0 < R) (a : ℕ) (θ t : ℂ) : Prop :=
  let A := ref.data z d 0 0 0 0 0 r ho hR
  ∃ (p : Location A false) (q : Location A true),
    p.inputScale = q.inputScale ∧ p.inputScale = A.scales a ∧
    p.theta = θ ∧ q.theta = t ∧ p.point = A.jets.common ∧ q.point = b.point ∧
    p.inversePeriods = b.inverse false ∧ q.inversePeriods = b.inverse true ∧
    (∀ i j, p.log i j = logJet i (b.log false j)) ∧
    ∀ i j, q.log i j = logJet i (b.log true j) +
      algebraMap ℂ _ (b.point (z.chart.torusAndLie (.inr j)) - 1)

variable {Γ : ℕ → Type} {ok : ℕ → Prop} {V : ℕ → Place}
  (g : ∀ i, ok i → Γ i → LiftGeometry S e R (V i)) (L : Ultrafilter ℕ)

attribute [local instance] Place.field

/-- One actual reference, including the omitted step, suffices
simultaneously for every choice of branches on the retained lifts. -/
theorem retained_locations {B : Scales.Band} {u : ℕ → ℝ} (hR : 0 < R)
    (hr : HasReference d g L)
    (ho : ∀ᶠ i in L.toFilter, ∀ hi x, (g i hi x).chart.ReadOrdinary B (u i)) :
    ∃ i hi x, let b := g i hi x
      (b.initial d).omitted = 0 ∧
      ∀ᶠ j in L.toFilter, ∀ hj y,
        let z := g j hj y
        ∃ (r : b.chart.SameRanks z.chart) (h : z.omitted d = b.omitted d),
          let A := b.data z d 0 0 0 0 0 r h hR
          A.jets.atPlace (V j) ∧
          OrdinaryAt B (u j) R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding ∧
          ∀ {a : ℕ} {θ t : ℂ}, 0 < a → θ ≠ 0 → t ≠ 0 → ∀ l : z.chart.Branches,
            l.Realized b z d r h hR a θ t := by
  obtain ⟨i, hi, x, hz, h⟩ := fixed_reference d g L hR hr ho
  refine ⟨i, hi, x, hz, ?_⟩
  filter_upwards [h] with j h' hj y
  obtain ⟨r, he, hp, hor⟩ := h' hj y
  refine ⟨r, he, hp, hor, ?_⟩
  intro a θ t ha hθ ht l
  let A := (g i hi x).data (g j hj y) d 0 0 0 0 0 r he hR
  exact exists_sampled_locations A ha hθ ht l.point l.log l.inverse l.graph

end
end SectionConjecture.LogBound.JointPlan.Centres
