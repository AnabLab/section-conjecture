import SectionConjecture.LogBound.SeedEstimates.AllGrades
import SectionConjecture.LogBound.SeedEstimates.DisplacedLeaf
import SectionConjecture.LogBound.SeedEstimates.GridSamples
import SectionConjecture.LogBound.SeedEstimates.IssuedVisits

/-!
# Defect of the paired notes on the actual moving circle

Trcal 114–189, [M] (D1)–(D5). Use the two directions of the displaced
leaf and the same phase and integral turn on both sides. Bound all
grades of the source, including those no wire selects. Thus a single
grid chosen before the sample suffices for its defect.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter HodgeState Transport.PeriodCalibration
open scoped Grid Alphabet

namespace Displaced

open Availability MarkedSystems FormalFlags FlagInterpolation
local instance : HodgeMetric.Rules := HodgeMetric.rules

variable [Tangent.Current] {n : Type} [Fintype n] [DecidableEq n]

/-- An ordinary input of the paired symbol. Keep the directions before
the embedding. No surjectivity of its map on complex points is needed. -/
structure Grade (n : Type) [Fintype n] [DecidableEq n] where
  X : Availability.HodgeEstimate n
  p : EmbeddingReturn X.B.D
  left : X.ι → ℂ
  right : X.ι → ℂ
  phase : ℂ → ℝ → ℂ
  turn : ℂ → ℝ → ℤ

namespace Grade

variable (g : Grade n)

/-- The standard state of the paired leaf in `LeafComparison`. -/
def mark (s : ℂ) (a : ℝ) : Smooth (n × n) :=
  (g.X.note g.p (g.p.φ ∘ g.left) s (g.phase s a) (g.turn s a)).tensor
    (g.X.note g.p (g.p.φ ∘ g.right) s (g.phase s a) (g.turn s a)).dual

/-- The ready window and the phase bounds only on the circle used
by the moving budget. Reserve one step for the horizontal edges. -/
def Fits (N : ℕ) (S : ℝ) (arg : Spin → ℝ) : Prop :=
  ∃ (d : ℕ) (u t : ℝ), d + d < N ∧ g.X.Good d ∧ g.X.Ready g.p.y u ∧
    ‖g.p.φ ∘ g.left‖ ≤ Real.exp u ∧ ‖g.p.φ ∘ g.right‖ ≤ Real.exp u ∧
    g.X.K * u < S ∧ g.X.K * u ≤ t ∧
    ∀ θ, let τ := g.phase (swirl S θ) (arg θ)
         ‖Puiseux.q τ‖ = Real.exp (-t) ∧ |τ.re| ≤ 1

/-- Positivity and integral transport for the actual pair. Its weight
bound uses exactly twice the estimate for the individual variation. -/
theorem regular {N : ℕ} {S : ℝ} {arg : Spin → ℝ} (h : g.Fits N S arg) (θ : Spin) :
    let x := g.mark (swirl S θ) (arg θ)
    x.Regular ∧ x.B.L < N := by
  obtain ⟨d, u, t, hd, good, ready, hl, hr, hS, ht, hq⟩ := h
  obtain ⟨hq, hz⟩ := hq θ
  have hs : ‖swirl S θ‖ < Real.exp (-(g.X.K * u)) := by
    rw [norm_swirl]
    exact Real.exp_lt_exp.mpr (neg_lt_neg hS)
  let j := g.turn (swirl S θ) (arg θ)
  have l := note_regular good ready hl hs ht hq hz j (a₀ := g.left) rfl
  have r := note_regular good ready hr hs ht hq hz j (a₀ := g.right) rfl
  have wl := (receipt good ready hl hs ht hq hz j).bound.trans_le good.L_le
  have wr := (receipt good ready hr hs ht hq hz j).bound.trans_le good.L_le
  exact ⟨l.tensor r.dual, (Nat.add_le_add wl wr).trans_lt hd⟩

end Grade

end Displaced

namespace ArchSlice

open MumfordTate.Spec

/-- The pairing bound used by the horizontal comparison, with the
enumerations of the chosen band. -/
abbrev BandPairing (b : TensorBand) (x : Smooth b.n) {k : ℝ} {a : ThermalData k}
    {t : Therm} (W : GridW a t) (D err : ℝ) (h : ℕ) := PairingBounds b x.B W D err h

/-- Changing the enumerations to the ones on the issued band leaves
the rank and weight tests unchanged. -/
theorem inBand_pairing (b : TensorBand) [e : DecidableEq b.n] [f : Fintype b.n]
    {k : ℝ} {a : ThermalData k} {t : Therm} {W : GridW a t}
    {N d h : ℕ} {D err : ℝ} (x : Smooth b.n)
    (grid : ∀ (l : TensorBand), Fintype.card l.n ≤ d →
      ∀ A : Pairing l.n, A.L < N → PairingBounds l A W D err h)
    (rank : Fintype.card b.n ≤ d) (small : x.B.L < N) :
    BandPairing b (inBand b x) W D err h := by
  cases Subsingleton.elim b.I.dec e
  cases Subsingleton.elim b.I.fin f
  exact grid b rank x.B small

namespace Moving

open Displaced

variable [Tangent.Current] {B : Type} [Fintype B] {n : B → Type}
    [∀ b, Fintype (n b)] [∀ b, DecidableEq (n b)]
    {k J ε : ℝ} (v : Moving (fun b => n b × n b) k J ε)
    (g : ∀ b (K : Region), v.R b K.len → Grade (n b))

/-- The full two-parameter source before choosing the signal angle. -/
def pairedNotes (s : ℂ) (a : ℝ) : ∀ b (K : Region), v.R b K.len → Smooth (n b × n b) :=
  fun b K q => (g b K q).mark s a

/-- Apply the defect event to the issued disk, without restricting the
set of grades to the bins used for the horizontal paths. -/
theorem paired_defect [OriginalSpaceLaws] [Arena.Facts] {a : ThermalData k}
    {W : GridW a v.temp} {N : ℕ} {arg : Spin → ℝ}
    (test : AllGrades (fun b => n b × n b) W N v.budget.η)
    (fits : ∀ b K q, (g b K q).Fits N (v.ℓ.S true) arg) :
    ∀ θ, (songs W (v.marks (v.pairedNotes g) arg) θ).Still v.temp.width
      (v.budget.η * Real.log k) := by
  apply test
  intro θ b K q
  obtain ⟨reg, bound⟩ := (g b K q).regular (fits b K q) θ
  exact ⟨reg, bound.le⟩

/-- The pairing estimate for each selected band, at the same tariff as
the grid. Only the rank bound on the original leaf types is needed. -/
theorem paired_cost {a : ThermalData k} {W : GridW a v.temp}
    {N d h : ℕ} {arg : Spin → ℝ} {D err : ℝ}
    (grid : ∀ (b : TensorBand), Fintype.card b.n ≤ d →
      ∀ A : Pairing b.n, A.L < N → PairingBounds b A W D err h)
    (rank : ∀ b, Fintype.card (n b) * Fintype.card (n b) ≤ d)
    (fits : ∀ b K q, (g b K q).Fits N (v.ℓ.S true) arg)
    (z : B × Fin v.N) (θ : Spin) :
    let b := band (fun i => n i × n i) v.p z
    let x := selected v.p (v.marks (v.pairedNotes g) arg) z θ
    BandPairing b (inBand b x) W D err h := by
  intro b x
  refine inBand_pairing b x grid ?_ ?_
  · change Fintype.card (n z.1 × n z.1) ≤ d
    rw [Fintype.card_prod]
    exact rank _
  · exact ((g z.1 (v.p.bin z).r (v.p.bin z).g).regular (fits _ _ _) θ).2

end Moving

end ArchSlice

end
end SectionConjecture.LogBound.SeedEstimates
