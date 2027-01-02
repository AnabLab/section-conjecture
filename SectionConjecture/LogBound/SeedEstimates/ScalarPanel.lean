import SectionConjecture.LogBound.SeedEstimates.ScalarBands

/-!
# Reading the full scalar invoice on both components

Choose the plan on the translated input bands. Then any primitive rows
with these band labels can be read in one pair of cyclic charts, without
changing the invoice. The graph comparison is the actual divided-power
formula in both components of every output entry.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ScalarColumns

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Modularity.Pat
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter DigitWindows
open CircleSeed MarkedWires Grid Groups JointPlan
open Construction PassiveWindows ProductDisks PriceBounds TorusLevels M5
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {Z : Systems} (a : Long Z → ℕ) (L : Region) (shift : Long Z → ℤ)
    {C : (ActiveRegister.scalar Z).α → ℕ → Type}
    (grade : ∀ j : Long Z, C (.inl j) (L.shift (shift j)).len)
    {S : Type} [Finite S] {v : TourFormats} {h d : ℕ}
    {w : Scales.Band} {δ Bc t : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
    {R : v.Reservation h d w hδ hB t}
    (p : TourFormats.ScalarBills R (fullFormats S Z (repeated (Z := Z) a)))

/-- All copies in the input register, before projection to scalar lines. -/
abbrev panelData := PairedData.pi fun i =>
  PairedData.stereo (powers (Z := Z) a i) (sourceBand (Z := Z) L shift i)

/-- The output order is the original arithmetic register, including
both positions of each shared entry. -/
theorem paid_panel (z : S) {k : ℝ} (hk : 1 ≤ k) (len : (L.len : ℝ) ≤ t * Real.log k)
    (empty : ∀ i, Nonempty (C i 0)) :
    ∃ plan : Plan C R.count,
    ∀ rows : ∀ i, BandRow (a i) (L.shift (shift i)) L,
    let A := panelData (Z := Z) a L shift
    let B := Band.regionWire L (ActiveRegister.scalar Z)
    ∃ (E : PairedData) (q : A.W →+ E.W) (j : B.W →+ E.W) (φ : DigitWindows.Pattern A.X B.X),
      Function.Surjective q ∧ Function.Injective j ∧
      (∀ x y, (∀ i b,
        (DP.eval (rowAt (Z := Z) a L shift rows i).q
          (m := 2 * repeated (Z := Z) a i) (fun n => x i (n, b))).val =
            (y (i, b)).val) ↔ q x = j y) ∧
      IssuedCharts.Presents A B E q j φ ∧
      let m := SamplePages.sample (seated (Z := Z) a L shift grade) φ
      Ready k m plan ∧
      ((p.bill z).invoice.order k m plan).recipe = (p.bill z).invoice.recipe ∧
      width (B.X × ((p.bill z).invoice.order k m plan).W) ≤
        (p.bill z).invoice.budget * Real.log k := by
  obtain ⟨plan, all⟩ := p.top_page z hk (K := sourceBand (Z := Z) L shift)
    (fun i => by rw [source_length]; exact len) empty (seated (Z := Z) a L shift grade)
  refine ⟨plan, ?_⟩
  intro rows A B
  obtain ⟨E, q, j, φ, onto, inj, graph, chart⟩ :=
    all (ActiveRegister.scalar Z) L (Equiv.refl _)
      (fun i => (rowAt (Z := Z) a L shift rows i).top)
  refine ⟨E, q, j, φ, onto, inj, ?_, chart⟩
  intro x y
  exact (forall_congr' fun i => ((rowAt (Z := Z) a L shift rows i).top_iff _ _).symm).trans
    (graph x y)

end
end SectionConjecture.LogBound.SeedEstimates.ScalarColumns
