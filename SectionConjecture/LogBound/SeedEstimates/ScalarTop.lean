import SectionConjecture.LogBound.SeedEstimates.FiniteDiagram
import SectionConjecture.LogBound.SeedEstimates.TateIssue
import SectionConjecture.LogBound.SeedEstimates.StationaryColumns

/-!
# Taking the scalar lines after the full source page

Fxstart 10–52, trcal 114–138 and 449–468. The arithmetic page uses
the whole paired panel of every source. Each block has its own band
and a relation with its final graded line. Put the simultaneous
relation into one pair of charts, in the order of the output register.
This allows the thermal rank of a source to exceed one.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.SeedEstimates
noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed Construction PassiveWindows ProductDisks PriceBounds TorusLevels
open M5 Grid Groups JointPlan
open scoped Grid Alphabet

namespace ScalarTop

variable {A : BlockShape} {K : A.J → Region} {D : FI} {r : Region}

/-- Both components of a scalar line are read at its original index. -/
def line (order : A.J ≃ D.α) (y : (Band.regionWire r D).W) (j : A.J) :
    (PairedData.stereo Unit r).W := fun u => y (order j, u.2)

/-- A relation for the two copies of every line. Each top quotient may
be defined only on a subgroup of the source panel. -/
def diagram (order : A.J ≃ D.α)
    (tops : ∀ j, FiniteDiagram (PairedData.stereo (A.W j) (K j)) (PairedData.stereo Unit r)) :
    FiniteDiagram (PairedData.pi fun j => PairedData.stereo (A.W j) (K j))
      (Band.regionWire r D) where
  holds x y := ∀ j, (tops j).holds (x j) (line (A := A) order y j)
  zero j := (tops j).zero
  sub h k j := (tops j).sub (h j) (k j)
  onto y := by
    choose x hx using fun j => (tops j).onto (line (A := A) order y j)
    exact ⟨x, hx⟩
  unique y h := by
    funext z
    obtain ⟨i, b⟩ := z
    obtain ⟨j, rfl⟩ := order.surjective i
    exact congrFun ((tops j).unique _ (h j)) ((), b)

/-- The graph of a surjective map is a valid line instruction, including
when the coordinates are changed before taking the top quotient. -/
def ofQuotient {I : Type} [Finite I] {L : Region}
    (f : (PairedData.stereo I L).W →+ (PairedData.stereo Unit r).W)
    (onto : Function.Surjective f) :
    FiniteDiagram (PairedData.stereo I L) (PairedData.stereo Unit r) where
  holds x y := f x = y
  zero := f.map_zero
  sub := by
    rintro x y u v rfl rfl
    exact map_sub f x u
  onto := onto
  unique _ h := h.symm.trans f.map_zero

end ScalarTop

namespace TourFormats.ScalarBills

variable {v : TourFormats} {h d : ℕ} {b : Scales.Band} {δ Bc L : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {s : ScalarFormats}
    {R : v.Reservation h d b hδ hB L} (p : ScalarBills R s)

open ScalarTop
local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

/-- The count and the plan pay for the full panel of every seed.
Only after seating these blocks do we read the top lines, with one
choice of charts for the relation at all later observations. -/
theorem top_page (z : s.Z) {k : ℝ} (hk : 1 ≤ k)
    {K : (s.page z).J → Region} (len : ∀ i, ((K i).len : ℝ) ≤ L * Real.log k)
    {C : s.B z → ℕ → Type} (empty : ∀ i, Nonempty (C i 0))
    (blocks : ∀ i, SamplePages.Block (s.ι z) C ((s.page z).W i) (K i)) :
    ∃ plan : Plan C R.count,
    ∀ (D : FI) (r : Region) (order : (s.page z).J ≃ D.α)
      (tops : ∀ j, FiniteDiagram (PairedData.stereo ((s.page z).W j) (K j))
        (PairedData.stereo Unit r)),
    let A := PairedData.pi fun j => PairedData.stereo ((s.page z).W j) (K j)
    let B := Band.regionWire r D
    ∃ (E : PairedData) (q : A.W →+ E.W) (j : B.W →+ E.W) (φ : DigitWindows.Pattern A.X B.X),
      Function.Surjective q ∧ Function.Injective j ∧
      (∀ x y, (∀ i, (tops i).holds (x i) (line (A := s.page z) order y i)) ↔ q x = j y) ∧
      IssuedCharts.Presents A B E q j φ ∧
      let m := SamplePages.sample blocks φ
      Ready k m plan ∧
      ((p.bill z).invoice.order k m plan).recipe = (p.bill z).invoice.recipe ∧
      width (B.X × ((p.bill z).invoice.order k m plan).W) ≤
        (p.bill z).invoice.budget * Real.log k := by
  obtain ⟨plan, all⟩ := p.seats z k hk len empty blocks
  refine ⟨plan, ?_⟩
  intro D r order tops A B
  obtain ⟨E, q, j, φ, onto, inj, graph, charts⟩ :=
    (diagram (A := s.page z) (K := K) order tops).issue
  have ready := (all φ).1
  obtain ⟨recipe, bound⟩ := (p.bill z).issued.sign _ _ _ ready
  exact ⟨E, q, j, φ, onto, inj, graph, charts, ready, recipe, bound⟩

end TourFormats.ScalarBills
end
end SectionConjecture.LogBound.SeedEstimates
