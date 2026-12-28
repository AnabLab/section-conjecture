import SectionConjecture.LogBound.SeedEstimates.FrameFormats
import SectionConjecture.LogBound.SeedEstimates.ReservedRates
import SectionConjecture.LogBound.SeedEstimates.IssuedVisits

/-!
# The measured frame tables at the reserved speeds

Trmark 155–220 and trcal 114–189. The bounds for every block
precede the speed and the wire limits. At the retained layer take
the intersection with its chart neighbourhoods. The frame names and
the inverse used for the notes stay fixed.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.FramePages

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Presentation CAT Circuit CalibratedSides Construction
open HodgeBounds Transport PeriodCalibration ArchSlice Wire.Letters
open TourFormats CircleSeed OrdinaryTree RootedSweep Topology
open scoped Grid Alphabet

local instance : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance : Arena.Facts := Arena.Facts.holds

variable (r : FramePages) {L : ∀ z, (Σ b, (r.frames z b).Tag) → Type}
    (c : ∀ z j, ShearRoutes (r.formats.block z j).gen (L z j))

/-- One speed allowance for every tower on the same page family.
The finite maximum for punctures and determinants includes the
blocks with no chart tags. -/
theorem rates (size : ∀ z, (Σ b, (r.frames z b).Tag) → ℝ) (threshold : ℕ) :
    ∃ (m : Caps (r.routes c)) (N rank : ℕ) (rate : GridInputs.CuspRates N rank)
      (h d : r.Z → ℕ) (floor : r.Z → ℝ),
      threshold ≤ N ∧
      (∀ z b, (r.frames z b).C.holes.card ≤ h z ∧ r.N z b ≤ N ∧ r.bound z b ≤ d z) ∧
      (∀ z b, Fintype.card (LeafSeat.cols (r.index z) b) ≤ rank) ∧
      ∀ w : WireLimits, ∃ A : r.formats.Bounds w,
        m.Framed w size (fun z j => (r.frames z j.1).C.holes.card) A ∧
        A.N = N ∧ A.holes = h ∧ A.det = d ∧
        (∀ z, A.floor z = max (floor z) (max w.C (w.C₀ : ℝ))) ∧
        ∀ {p q : ℕ} {b : Scales.Band} {δ Bc L₀ : ℝ} {hδ : 0 < δ} {hB : 0 ≤ Bc}
          (R : r.formats.Reservation p q b hδ hB L₀),
        ∃ (index : r.Z ↪ ℕ) (book : ∀ speed, Orders R A w.tariff speed) (H : ℝ),
          (∀ speed z, (book speed).index z = index z ∧ (book speed).rank z = rank) ∧
          ∀ (vr : Grid.Rates), vr = rate.rates → ∀ z,
            (book vr.speed).depth z ≤ max (A.floor z) rate.u ∧
            max (A.floor z) rate.u ≤ H := by
  obtain ⟨n, bound, hn⟩ := r.floors
  choose P hp using fun z =>
    (Set.finite_range (fun b => (r.frames z b).C.holes.card)).bddAbove
  obtain ⟨m, N, rank, rate, h, d, floor, hN, hd, hr, next⟩ :=
    (r.routes c).reserved_rates size (fun z j => (r.frames z j.1).C.holes.card)
      (max n threshold) P bound
  refine ⟨m, N, rank, rate, h, d, floor, (le_max_right _ _).trans hN, ?_, hr, ?_⟩
  · exact fun z b => ⟨(hp z ⟨b, rfl⟩).trans (hd z).1,
      (hn z b).1.trans ((le_max_left _ _).trans hN), (hn z b).2.trans (hd z).2⟩
  · intro w
    obtain ⟨A, fr, N', holes, det, scheme, books⟩ := next w
    exact ⟨A, fr, N', holes, det, scheme, fun R => books R w.tariff⟩

/-- Keep both neighbourhoods at the original chart. The extended
weight and determinant bounds do not alter the column names. -/
theorem measured_columns (m : Caps (r.routes c))
    (z : r.Z) {N d : ℕ} (large : ∀ b, r.N z b ≤ N ∧ r.bound z b ≤ d)
    (V : ∀ j, Set (r.formats.T z j))
    (hV : ∀ j, V j ∈ 𝓝ˢ (r.formats.base z j))
    (b : r.B z) (l : (r.frames z b).Tag) (A : Region)
    (names : (c z ⟨b, l⟩).name = (r.frames z b).G.name) :
    let F := r.measured z large (fun j => m.U z j ∩ V j) b
    F.V l ∈ 𝓝ˢ ((r.frames z b).V l) ∧
    ∀ y ∈ F.P.landing, F.P.base y ∈ F.V l →
      F.P.base y ∈ V ⟨b, l⟩ ∧ ∀ i,
        FrameBound (F.G.chart.B y) (F.G.chart.F y) (F.G.block.gen.note (F.G.name i) y)
          (m.M z b) := by
  intro F
  exact ⟨Filter.inter_mem (m.mem z ⟨b, l⟩) (hV ⟨b, l⟩),
    fun y hy hu => ⟨hu.2, r.columns c m z b l A names y hy hu.1⟩⟩

open HodgeBounds.DiagramBounds HodgeBounds.FourierGates HodgeState
open Seating Arena SeedCompilation

/-- The grid test at the measured intersection uses the original witness
for the location, including its tag, point and two flag readings. -/
theorem measured_grid (m : Caps (r.routes c))
    (z : r.Z) {N d : ℕ} (large : ∀ b, r.N z b ≤ N ∧ r.bound z b ≤ d)
    (V : ∀ j, Set (r.formats.T z j))
    {k : ℝ} {a : ThermalData k} {t : Therm} (W : GridW a t)
    {n : ℕ} {J e ρ H : ℝ}
    (grid : OnGrid (r.formats.ι z) n W J e ρ (Located (r.formats.chart z) V H k)) :
    let F := r.measured z large (fun j => m.U z j ∩ V j)
    OnGrid (LeafSeat.cols (r.index z)) n W J e ρ
      (Located (Tag := fun b => (F b).Tag) (T := fun j => (F j.1).T)
        (P := fun j => (F j.1).P) (β := fun j => (F j.1).G.block)
        (fun j => (F j.1).G.chart) (fun j => (F j.1).V j.2) H k) := by
  intro F R p hp
  obtain ⟨bank, visit⟩ := grid p hp
  refine ⟨bank, ?_⟩
  intro v i θ loc
  obtain ⟨l, x, hx, had, hB, hF⟩ := loc
  exact visit v i θ ⟨l, x, hx.2, had, hB, hF⟩

end SectionConjecture.LogBound.SeedEstimates.FramePages
