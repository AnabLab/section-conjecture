import SectionConjecture.LogBound.TraceCharts.SeedIssueOrder
import SectionConjecture.LogBound.PriceChange.SelectedJobs

/-!
# A single menu selection on the joint seed cover

Trchoice 371–425 and trmark 189–219. Each request and alternative has
one pair of format choices. All five entries use the actual product of
the frames, including any singleton source vertices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.SeedLines.AtOrder

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts Polynomial
open JointPlan.Centres OperandLetters SpreadSheets

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)


variable {h d : ℕ} {Alt : Type} [Fintype S] [∀ t, Fintype (J t)]
  (F : ∀ (_ : Request h d) (_ : Alt) t, SeedFrames (a.line t).cage.W)
  (levels : Request h d → Alt → S → ℕ)
  (e : Request h d → Alt → ℕ+)
  (he : ∀ ν y t, Nat.card (GL (F ν y t).I (ZMod (2 ^ levels ν y t))) ∣ (e ν y).val)

open SeedEstimates SeedEstimates.TourFormats SeedEstimates.TourFormats.ScalarBills

variable {v : TourFormats} {b : Scales.Band} {δ Bc L₀ : ℝ}
    {hδ : 0 < δ} {hB : 0 ≤ Bc} {sf : ScalarFormats}
    {R : v.Reservation h d b hδ hB L₀} {p : ScalarBills R sf}
    {depth time : ℕ} {T₀ : ℝ} (book : p.Menus depth time T₀)
    (pick : Request h d → Alt → Choices v sf)

variable (ξ : C.P.Cover B.ring →+* ℂ) [Fintype Alt]
  [IsDomain B.ring] [Nontrivial (C.P.Cover B.ring)]
  [Module.Free (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover B.ring)]
  (Z : LiftPairing (S := Localization.Away C.P.d) (C.P.Cover B.ring) k)
  (delay : ℕ → ℕ) {κ : ℝ} (hk : 1 < κ) (i : ℕ)

attribute [local instance] fibreFintype LiftPairing.fibreNonempty SpreadSheets.domain

local notation "tbl" => issueFactors a F levels e he (fun ν y => book.templates (ν, pick ν y))

variable (lifts : ℕ+) (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d)
  (C.P.Cover B.ring))

local notation "issued" => TorusLevels.PreparedPlan.FramesAt.table
  (SpreadFrames.generic (SpreadSheets.Family.spread (SeedFactors.family tbl) ξ)) lifts

include Z i hlifts in
/-- The menu chosen before issuing the table controls its size and
the scores of all its tests. Every later window uses the actual number
of sheets of this table, at every replica. -/
theorem booked_table :
    (∀ ν y, ((tbl).family.spread ξ).five ν y = book.templates (ν, pick ν y)) ∧
    (issued).prescription.limit + 2 ≤ book.N ∧
    ∀ ν y,
      (∀ j, let r := book.entry ν (pick ν y) j
        r.index = Menus.choice (pick ν y) j ∧
        r.plan.design r.pick = ((issued).five ν y).reading j ∧
        (((issued).five ν y).reading j).pair.scoreBound ≤ book.N) ∧
      ∀ m w : ℕ, (((issued).terms delay hk).marks m ν y : ℕ) * w =
        sheetCount a (F ν y) (levels ν y) (e ν y) (he ν y) w := by
  have size := book.size pick (issued) (fun _ _ => rfl)
  refine ⟨fun _ _ => rfl, size.1, fun ν y => ⟨?_, ?_⟩⟩
  · intro j r
    exact ⟨book.entry_index ν (pick ν y) j, r.design, size.2 ν y j⟩
  · intro m w
    exact issueSize a F levels e he (fun z x => book.templates (z, pick z x)) ξ ν y
      Z delay hk i w lifts hlifts m

end SectionConjecture.LogBound.TraceCharts.SeedLines.AtOrder
