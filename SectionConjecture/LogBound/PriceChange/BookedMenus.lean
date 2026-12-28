import SectionConjecture.LogBound.PriceChange.FinitePairs
import SectionConjecture.LogBound.JointPlan.Centres.SpreadFrames

/-!
# Fix the thermal plans before numbering the marked fibres

Trcal 153–189 and trchoice 371–425. Select both plans for each of
the finite menu pairs at the signal margin of the eventual packet.
Later alternatives may use the same pair repeatedly. Repetitions
and the degrees of the covers do not change the thermal plans.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.PairPlan

noncomputable section

open Filter OperandLetters OAI.NumberTheory.Transcendence PeriodBounds

variable {h d : ℕ} {I : Type} [Fintype I]
    (u v : Request h d → I → Input) (s time : ℕ) (J T₀ : ℝ) {δ : ℝ}

open JointPlan.Centres LeafPlacement LeafTemplates HodgeBounds VolumeComparison LeafLinks

section

variable {U : Type} [CommRing U] {A : Type}
    {u v s time J} {E : ℕ}
    (o : ∀ ν j, (u ν j).Main s time J E (δ / 100 / 4))
    (a : ∀ ν j, (v ν j).Arc s time J E (δ / 100 / 4))
    (pick : Request h d → A → I)
    {L : Request h d → A → Type} [∀ ν y, Fintype (L ν y)]
    (F : ∀ ν y, L ν y → Type) [∀ ν y j, CommRing (F ν y j)]
    [∀ ν y j, Algebra U (F ν y j)] [∀ ν y j, Module.Finite U (F ν y j)]
    [∀ ν y j, Nontrivial (F ν y j)] [∀ ν y j, Algebra.Etale U (F ν y j)]

omit [Fintype I] in
/-- Install the selected plans on the supplied covers, including all
repetitions in the assignment of alternatives to menu pairs. -/
def spread :
    SpreadFrames U h d A where
  J := L
  F := F
  five ν y := five (o ν (pick ν y)) (a ν (pick ν y))

variable [IsDomain U]

omit [Fintype I] in
/-- The arithmetic lookup and both scaled designs use exactly those
plans. The first equality supplies the selection in ListTerms.packet. -/
theorem spread_designs {k : ℝ} (hk : 0 < k) (lifts : ℕ+) (ν : Request h d) (y : A) :
    let b := spread (U := U) o a pick F
    let p := o ν (pick ν y)
    let q := a ν (pick ν y)
    (b.table lifts).prescription.five ν y = five p q ∧
    (∀ j : Ordinary,
      pairDesign (scaled_pair_fits p.fit hk) (.leaf j) p.q p.hc p.K p.hz =
        (b.five ν y).reading j.val) ∧
    pairDesign (scaled_pair_fits q.fit hk) (.leaf ()) q.q q.hc q.K q.hz =
        (b.five ν y).reading .H :=
  ⟨rfl, ordinary_scaled _ _ hk, arc_scaled _ _ hk⟩

end

/-- Choose the job format and the two plans together. The condition on
the format can include both uniform invoice estimates. The same plans
work at every later number of lifts and every fibre degree, even for
an empty set of alternatives. -/
theorem booked_menus (hδ : 0 < δ) {jobs : ℕ → Prop}
    (large : ∀ᶠ E in atTop, jobs E) :
    ∃ E, jobs E ∧
      ∃ (o : ∀ ν j, (u ν j).Main s time J E (δ / 100 / 4))
        (a : ∀ ν j, (v ν j).Arc s time J E (δ / 100 / 4)) (N : ℕ),
        (∀ ν j, (o ν j).Bounds T₀ N ∧ (a ν j).Bounds T₀ N) ∧
        let templates := fun x : Request h d × I => five (o x.1 x.2) (a x.1 x.2)
        ∀ {A : Type} [Fintype A] (choose : Request h d → A → I)
          (L : FibreTable h d A), (∀ ν y, L.five ν y = templates (ν, choose ν y)) →
          L.prescription.limit + 2 ≤ N ∧
          ∀ ν y,
            (∀ t, ((L.five ν y).reading t).pair.scoreBound ≤ N) ∧
            (∀ j : Ordinary, (L.five ν y).reading j.val = (o ν (choose ν y)).design j) ∧
            (L.five ν y).reading .H = (a ν (choose ν y)).design () := by
  obtain ⟨E, hE⟩ := large.exists
  have pos : 0 < δ / 100 / 4 := by positivity
  obtain ⟨o, a, N, bound, cost, scores⟩ :=
    exists_family u v s time J E T₀ pos 1 (fun _ _ _ => 1)
  refine ⟨E, hE, o, a, N, cost, ?_⟩
  intro templates A inst choose L uses
  constructor
  · refine (Nat.add_le_add_right ?_ 2).trans bound
    refine Finset.sup_le fun x _ => ?_
    change ((L.five x.1 x.2.1).reading x.2.2).pair.letters ≤ _
    rw [uses]
    exact (prescriptions o a 1 (fun _ _ _ => 1)).letters_le x.1 (choose x.1 x.2.1) x.2.2
  · intro ν y
    rw [uses]
    exact ⟨fun t => (scores ν (choose ν y) t).2, ordinary _ _, rfl⟩

end
end SectionConjecture.LogBound.PriceChange.PairPlan
