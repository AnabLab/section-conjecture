import SectionConjecture.LogBound.JointPlan.Centres.Retention
import SectionConjecture.LogBound.RankProfiles.Rows

/-!
# A reference for the retained lifts

Trrank 7–38, 235–268. Choose the reference before the profiles
are read. At this stage we need its ranks and omitted step. The
five real fields in the initial Hodge record may all be set to
zero because every profile replaces all five simultaneously.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Filter OAI.NumberTheory.Transcendence.Groups

variable {S : MarkedWires.Shape} {h R : ℕ} {e : Even h} {v : Place}
  (ref : LiftGeometry S e R v) (d : ℕ)

namespace LiftGeometry

/-- One Hodge record before any readings of the displays. -/
def initial : Ranks.Hodge h d R := ref.hodge d 0 0 0 0 0

/-- The model at the profile has the measured lengths and exactly
the smooth slices, Hodge types and omitted index of the reference. -/
theorem model_initial (x : RankProfiles.Data) :
    RankProfiles.model (ref.initial d) x =
      ref.hodge d (x .scalar) (x .base) (x .eqs) (x .inputs) (x .output) := rfl

/-- Every row calculation, including G, is independent of the lengths
installed before reading the profile. -/
theorem value_initial (a : RankProfiles.Row) (x : RankProfiles.Data)
    (l base eqs X out : ℝ) :
    RankProfiles.value (ref.initial d) a x =
      RankProfiles.value (ref.hodge d l base eqs X out) a x := rfl

end LiftGeometry

variable {Γ : ℕ → Type} {ok : ℕ → Prop} {V : ℕ → Place}
  (g : ∀ i, ok i → Γ i → LiftGeometry S e R (V i)) (L : Ultrafilter ℕ)

/-- The retained comparison uses a lift of the sample itself.
The reference can already be fixed when the later choice of good
indices and of representatives has yet to be made. -/
def HasReference : Prop :=
  ∃ i hi x, let b := g i hi x
    b.omitted d = 0 ∧
    ∀ᶠ j in L.toFilter, ∀ hj y, b.chart.SameRanks (g j hj y).chart ∧
      (g j hj y).omitted d = b.omitted d

attribute [local instance] Place.field

/-- Keep the actual reference and transports, so that the same
centres can be used to construct the two locations. At every lift,
transport preserves the tested embedding and ordinary bounds. -/
theorem fixed_reference {B : Scales.Band} {u : ℕ → ℝ} (hR : 0 < R)
    (hr : HasReference d g L)
    (ho : ∀ᶠ i in L.toFilter, ∀ hi x, (g i hi x).chart.ReadOrdinary B (u i)) :
    ∃ i hi x, let b := g i hi x
      (b.initial d).omitted = 0 ∧
      ∀ᶠ j in L.toFilter, ∀ hj y,
        let z := g j hj y
        ∃ (r : b.chart.SameRanks z.chart) (h : z.omitted d = b.omitted d),
          let A := b.data z d 0 0 0 0 0 r h hR
          A.jets.atPlace (V j) ∧
          OrdinaryAt B (u j) R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding := by
  obtain ⟨i, hi, x, hz, h⟩ := hr
  refine ⟨i, hi, x, hz, ?_⟩
  filter_upwards [h, ho] with j hj hu
  intro hk y
  obtain ⟨r, he⟩ := hj hk y
  exact ⟨r, he, (g i hi x).retained_data (g j hk y) 0 0 0 0 0 r he hR (hu hk y)⟩

end
end SectionConjecture.LogBound.JointPlan.Centres
