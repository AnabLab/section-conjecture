import SectionConjecture.LogBound.BoundaryCosts.PaidPair
import SectionConjecture.LogBound.SeedEstimates.BoundedRows
import SectionConjecture.LogBound.SeedEstimates.MovingGrades
import SectionConjecture.LogBound.SeedEstimates.TourAt

/-!
# The moving tests at a physical address

Trmark 163–220 and trcal 114–312. At the assigned price use the band
selected from the same pairing as the full defect test. The original
letters and the based excursions determine both comparisons. The disk
comparison and the scalar preparation are inputs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice
open Construction BoundaryCosts Schanuel.ThermalPrice
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

open MarkedCharts MovingGates MumfordTate.Spec

variable {B : Type} [Fintype B] {n : B → Type}
    [∀ b, DecidableEq (n b)] [∀ b, Fintype (n b)]
    {k η J ε G : ℝ} {M : ℕ}

namespace Wire

/-- The bound to put into the price list. It uses only the fixed
registers and the determinant bound, before any grids or levels. -/
def formatRows (ι : B → Type) [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    (Ddet : ℕ) : ℕ :=
  (common_bound ι Ddet bounded_rows).choose

/-- Every selected band can use the same row bound. -/
theorem reduces_formatRows (ι : B → Type) [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    (Ddet : ℕ) (b : B) : Reduces (ι b) Ddet (formatRows ι Ddet) :=
  (common_bound ι Ddet bounded_rows).choose_spec b

end Wire

variable [OriginalSpaceLaws] [Arena.Facts] {e : ℝ}
  {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

namespace Paired

open ShearCalibration AnnularComparison HodgeState Transport.PeriodCalibration
open JointPlan.Centres

variable {L : ℕ} {D err : ℝ} (v : Moving (fun b => n b × n b) k J ε)

local notation "bill" => v.bill L D M
local notation "H" => wireBound (fun b => n b × n b) v.N J

variable [Tangent.Current]

/-- Construct the paired preparation without assuming the moving
defect, the location estimates, any visits or the vertical paths. -/
def of_grades (η' : ℝ) (scalar : Program k η' J ε)
    (power : v.ℓ.S true = k ^ e) (exponent : e ≤ w.βmax)
    (span : Lengths.span ((v.N : ℝ) * v.N) v.temp.width J (ε / 4) ≤ w.L)
    (W : GridW (retained a) v.temp)
    (g : ∀ b (K : Region), v.R b K.len → Displaced.Grade (n b))
    (arg : Spin → ℝ) {sector : Set ℝ} (angles : ∀ θ, arg θ ∈ sector)
    {X : Type} [AddCommGroup X] (eM : X ≃+ v.Y)
    (y : ℂ → a.c.fuel.A X)
    (stage_spec : SpecAt v.temp.width k (v.ℓ.S true) w.C (ε / 16)
      (v.onBand W (v.pairedNotes g) eM) y sector)
    {N rank : ℕ} (test : AllGrades (fun b => n b × n b) W N v.budget.η)
    (fits : ∀ b K q, (g b K q).Fits N (v.ℓ.S true) arg)
    (card : ∀ b, Fintype.card (n b) * Fintype.card (n b) ≤ rank)
    (hJ : 0 ≤ J) (ready : Ready k v.m v.p)
    {D₀ H₀ u t C : ℝ} {m n₀ C₀ N₀ Ddet : ℕ}
    (cost : ∀ (b : TensorBand), Fintype.card b.n ≤ rank →
      ∀ A : Pairing b.n, A.L < N → PairingBounds b A W D (err*η) N₀)
    (entry : PricedEntry (fun b => n b × n b) (bill) η G v.A (J + v.temp.width) err D₀ H₀ u t C
      m n₀ C₀ N₀ (Wire.formatRows (fun b => n b × n b) Ddet) a.c.fuel)
    (issued : ∀ z : B × Fin v.N, (v.r z).Issued k D₀ H₀ u t C m n₀ C₀)
    (holes : ∀ z : B × Fin v.N, (v.r z).S.C.holes.card ≤ N₀)
    {r : ℝ} (rate : 0 ≤ r)
    (small : v.temp.width * (2 * H + v.temp.width) * (2 * √H * r) ≤ ((bill).e / 2) ^ 2)
    {Tag : B → Type} {T₀ : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T₀ j)]
    {P : ∀ j, MarkedLines (T₀ j)} {β : ∀ j, MarkedBlock (P j) ((fun b => n b × n b) j.1)}
    {E : ∀ j, ArchChart (β j)} {V : ∀ j, Set (T₀ j)}
    {H' : ℝ} (large : D ≤ H') (hk : 0 ≤ k)
    (grid : OnGrid (fun b => n b × n b) v.N (a := retained a) W J (bill).e r (Located E V H' k))
    (letters : ∀ z : B × Fin v.N, (v.r z).Letters)
    (jets : ∀ z : B × Fin v.N,
      Adapter.volume (band (fun b => n b × n b) v.p z) J v.temp.width k ≠ 0 →
      Moving.firstJets ≤ (v.r z).C)
    (tour : ∀ (z : B × Fin v.N) (wet : (v.r z).Wet),
      let s := HodgeState.selected (ι := fun b => n b × n b) v.p (v.marks (v.pairedNotes g) arg) z
      (letters z).TourAt wet k v.temp.width D L Ddet N
        (fun θ => inBand (band (fun b => n b × n b) v.p z) (s θ))
        (fun θ => (labels (s θ) (v.p.bin z).r).toEquiv)
        (fun θ => ChartStart (ι := fun b => n b × n b) E V z.1 (s θ)))
    (paths : ∀ z, CuspPath.Family scalar.P scalar.o scalar.d (band scalar.ι scalar.p z))
    (cusp : scalar.mesh = tateMesh paths)
    [∀ b, Fintype (scalar.ι b)] [∀ b, DecidableEq (scalar.ι b)]
    (ω : ℤ → ComplexState a.c.fuel.A scalar.temp Unit)
    (x : Spin → HodgeState.Flags scalar.ι scalar.R) (f : HodgeState.Flags scalar.ι scalar.R)
    {δ : ℝ} (hd : 0 ≤ δ)
    (mark : ∀ θ b r g, (f b r g).m = (x θ b r g).m)
    (close : ∀ θ b r g, dist ((f b r g).roll ω) ((x θ b r g).roll ω) ≤ δ)
    (room : √(Nat.card scalar.m.src.J : ℝ) * δ ≤ ε / 16 * √(Real.log k))
    (height : 0 ≤ scalar.ℓ.S true)
    (still : ∀ θ, (HodgeState.states ω (x θ)).Still scalar.temp.width
      (scalar.budget.η * Real.log k))
    (fixed : scalar.Calibration (retained a) I (fun θ => HodgeState.states ω (x θ))) :
    Paired a (fun b => n b × n b) I w η J ε e G M := by
  have both (z : B × Fin v.N) (wet : (v.r z).Wet) :=
    (letters z).located_tour wet (ι := fun b => n b × n b) (E := E) (V := V) (i := z.1)
      hk large (holes z) (v.paired_cost g cost card fits z)
      (tour z wet)
  have tests := entry.2 v.r issued holes
  exact of_visits v η' scalar power exponent span W (v.pairedNotes g) arg angles eM y stage_spec
    (v.paired_defect g test fits) hJ ready (Wire.reduces_formatRows (fun b => n b × n b) Ddet)
    entry issued holes rate small grid
    (fun z => (both z ((v.r z).wet_of_room (tests.price.room z))).1)
    letters (fun z θ wet => (both z wet).2.1 θ) IsVertex.zero_arc_support
    (fun z hz => ⟨jets z hz, fun wet => (both z wet).2.2⟩)
    paths cusp ω x f hd mark close room height still fixed

end Paired

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
