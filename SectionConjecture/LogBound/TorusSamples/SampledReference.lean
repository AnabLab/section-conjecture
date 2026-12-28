import SectionConjecture.LogBound.TorusSamples.ReferenceRows

/-!
# The omitted index at the sampled point of the arc

At the torsion origin the holomorphic constants vanish. At the
sampled point the omitted step can be different (trperiod 1321–1325).
Keep the original chart ranks, then select the omitted step using
the common vanishing test on each fibre. The representative realizing
the two selections is still one of the retained lifts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSamples.Reserved

open Filter OAI.NumberTheory.Transcendence.Groups JointPlan.Centres MvPolynomial

variable {S : MarkedWires.Shape} {h R : ℕ} {v : Place} {e : Even h}

/-- Change only the arc marking, leaving the common path and all
the labels of the row in place. -/
def Row.sampled (a : Row S h R v) (p : Paths h) (arc : PeriodMarking e) :
    LiftGeometry S e R v :=
  { a.mark e p with marking := fun u => if u then arc else p.marking e false }

/-- Test the first-half constants, without choosing a complementary lift. -/
def atOrigin (arc : PeriodMarking e) : Prop :=
  ∀ j : Fin h, j.val < h / 2 → constantCoeff (arc.coord (X j)) = 0

theorem Row.sampled_omitted (a : Row S h R v) (p : Paths h) (arc : PeriodMarking e)
    (d : ℕ) [Decidable (atOrigin arc)] :
    (a.sampled p arc).omitted d = if atOrigin arc then 0 else d := by
  change omittedIndex (arc.coefficients d).basis = _
  split
  · exact arc.omittedIndex_eq_zero_of_zero_constant d ‹_›
  · rename_i hne
    apply arc.omittedIndex_eq_degree_of_nonzero_constant d
    unfold atOrigin at hne
    push Not at hne
    exact hne

variable {Γ : ℕ → Type} {ok : ℕ → Prop} {V : ℕ → Place}
    {B : Scales.Band} {u : ℕ → ℝ}
    (d : ℕ) (L : Ultrafilter ℕ) (hok : ∀ᶠ i in L.toFilter, ok i)
    (row : ∀ i, ok i → Row S h R (V i)) (m : ℕ)
    (hm : ∀ i hi, Nat.card (row i hi).chart.pointVariables.α = m)
    (hΓ : ∀ i, ok i → Nonempty (Γ i)) (path : ∀ i, ok i → Γ i → Paths h)
    (arc : ∀ i, ok i → Γ i → PeriodMarking e)

attribute [local instance] Place.field

include hok hm hΓ in
set_option maxHeartbeats 400000 in
/-- The omitted step can vary with the stage. Only the vanishing
of all holomorphic constants must agree on each retained fibre. -/
theorem Row.sampled_reference (hR : 0 < R)
    (agree : ∀ᶠ i in L.toFilter, ∀ hi x y,
      atOrigin (arc i hi x) ↔ atOrigin (arc i hi y))
    (ordinary : ∀ᶠ i in L.toFilter, ∀ hi, (row i hi).chart.ReadOrdinary B (u i)) :
    let g := fun i hi x => (row i hi).sampled (path i hi x) (arc i hi x)
    ∃ i hi x, let b := g i hi x
      (b.omitted d = 0 ∨ b.omitted d = d) ∧
      ∀ᶠ j in L.toFilter, ∀ hj y,
        let z := g j hj y
        ∃ (r : b.chart.SameRanks z.chart) (h : z.omitted d = b.omitted d),
          let A := b.data z d 0 0 0 0 0 r h hR
          A.jets.atPlace (V j) ∧
          OrdinaryAt B (u j) R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding := by
  classical
  intro g
  obtain ⟨i₀, hi₀, x₀, _, ranks⟩ := Row.reference d e L hok row m hm hΓ path
  have supply : ∀ᶠ i in L.toFilter, ∃ b : Bool, ∀ hi x,
      (g i hi x).omitted d = if b then 0 else d := by
    filter_upwards [hok, agree] with i hi same
    obtain ⟨x⟩ := hΓ i hi
    refine ⟨decide (atOrigin (arc i hi x)), ?_⟩
    intro hj y
    dsimp only [g]
    rw [sampled_omitted]
    simp only [decide_eq_true_eq, same hi y x]
  obtain ⟨b, hb⟩ := Ultrafilter.eventually_exists_iff.mp supply
  obtain ⟨i, hi, rk, step⟩ := (hok.and (ranks.and hb)).exists
  obtain ⟨x⟩ := hΓ i hi
  refine ⟨i, hi, x, ?_, ?_⟩
  · rw [step hi x]
    cases b <;> simp
  · filter_upwards [ranks, hb, ordinary] with j rj hj ho
    intro hgood y
    have h := (rk hi x).1
    have h' := (rj hgood y).1
    have r : (g i hi x).chart.SameRanks (g j hgood y).chart :=
      ⟨fun l => (h.point l).symm.trans (h'.point l),
       fun l => (h.equations l).symm.trans (h'.equations l),
       fun l => (h.arc l).symm.trans (h'.arc l)⟩
    have he := (hj hgood y).trans (step hi x).symm
    exact ⟨r, he, (g i hi x).retained_data (g j hgood y) 0 0 0 0 0 r he hR (ho hgood)⟩

end SectionConjecture.LogBound.TorusSamples.Reserved
