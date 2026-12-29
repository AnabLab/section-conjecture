import SectionConjecture.LogBound.PriceChange.ReservedJobs

/-!
# Thermal designs at the two reserved invoices

Trcal 153–189 and trchoice 371–425. The four ordinary tests
use the same entry. The fifth uses an independently indexed pair.
A later packet may repeat a pair, omit it or use an empty table.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.TourFormats.ScalarBills

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds OperandLetters PriceChange Filter
open CatalogueLevels.PhysicalLayer

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d b hδ hB L} (p : ScalarBills R s)

/-- The two choices of a moving and a scalar format, in table order. -/
abbrev Choices (v : TourFormats) (s : ScalarFormats) :=
  (v.Z × s.Z) × (v.Z × s.Z)

/-- The permitted list of designs. The scale bound is uniform in
the number of lifts and the number of marks above each lift. -/
structure Menus (depth time : ℕ) (T₀ : ℝ) where
  E : ℕ
  paid : p.Pays E
  /-- Trchoice 371–425 and trcal 194–258. The original pages can be priced
  before any measured array is available. This bound also applies on H. -/
  crewBound : ∀ i, p.fees i + HodgeBounds.DiagramBounds.size (p.recipes i).pile ≤ (E : ℝ)
  main : ∀ (_ : Request h d) (l : Choices v s), (p.input l.1).Main depth time R.J E (δ / 100 / 4)
  arc : ∀ (_ : Request h d) (l : Choices v s), (p.input l.2).Arc depth time R.J E (δ / 100 / 4)
  N : ℕ
  bound : ∀ ν j, (main ν j).Bounds T₀ N ∧ (arc ν j).Bounds T₀ N
  size : ∀ {A : Type} [Fintype A] (pick : Request h d → A → Choices v s)
      (table : FibreTable h d A),
    (∀ ν y, table.five ν y = PairPlan.five (main ν (pick ν y)) (arc ν (pick ν y))) →
    table.prescription.limit + 2 ≤ N ∧
      ∀ ν y t, ((table.five ν y).reading t).pair.scoreBound ≤ N

/-- Choose the menus before the packet, using the invoice bound
for every full product, including repeated copies. -/
theorem menus (S : MarkedWires.Shape) (width ε : ℝ) (time : ℕ) (T₀ : ℝ) :
    ∃ m : p.Menus ((S.format width).levels ε) time T₀,
      ∀ j l, ReferenceBound m.E
        (jointReference S width ε time R.J j (p.input l).left (p.input l).right) := by
  let depth := (S.format width).levels ε
  have crew : ∀ᶠ E : ℕ in atTop,
      ∀ i, p.fees i + HodgeBounds.DiagramBounds.size (p.recipes i).pile ≤ (E : ℝ) :=
    eventually_all.mpr fun i => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have large := ((p.eventually_pays S width ε time).and crew).and
    (uniform_references S width ε time R.J (fun l => (p.input l).left)
      (fun l => (p.input l).right))
  let _ := Fintype.ofFinite (Choices v s)
  obtain ⟨E, paid, o, a, N, bound, use⟩ :=
    PairPlan.booked_menus (fun (_ : Request h d) (l : Choices v s) => p.input l.1)
      (fun _ l => p.input l.2) depth time R.J T₀ hδ large
  refine ⟨⟨E, paid.1.1, paid.1.2, o, a, N, bound, ?_⟩, fun j l => paid.2 j l l⟩
  intro A inst pick table select
  obtain ⟨le, tags⟩ := use pick table select
  exact ⟨le, fun ν y => (tags ν y).1⟩

theorem booked_depth (S : MarkedWires.Shape) (width ε : ℝ) (j : Test) :
    PairPlan.rayDepth ((S.format width).levels ε) j = referenceDepth S width ε j := by
  cases j <;> rfl

variable {p} {depth time : ℕ} {T₀ : ℝ}

/-- Register exactly this finite family in `Coverage.ListTerms`. -/
def Menus.templates (m : p.Menus depth time T₀) (l : Request h d × Choices v s) : Five :=
  PairPlan.five (m.main l.1 l.2) (m.arc l.1 l.2)

end
end SectionConjecture.LogBound.SeedEstimates.TourFormats.ScalarBills
