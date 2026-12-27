import SectionConjecture.LogBound.SeedEstimates.IssuedTraversal
import SectionConjecture.LogBound.SeedEstimates.ShiftedVisits

/-!
# Realize the visits at every issued address on the grid

Choose the chart neighbourhoods before the tolerance. The event
simultaneously tests the marker bank and both endpoints of every
tour in every plan of the specified format (trcal 114–189).
-/


set_option autoImplicit false
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter Topology
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates Schanuel.MovingFlags HodgeState Transport.PeriodCalibration
open scoped Grid Alphabet UpperHalfPlane

variable [OriginalSpaceLaws] [Arena.Facts] {α : Type} {k : α → ℝ}
    {a : ∀ i, ThermalData (k i)} {U : Ultrafilter α} {grows : Tendsto k U atTop}
    {N : ℕ} {t : Therm} {W : Square (HodgeState.sequence a grows).B t}
    {B : Type} [Fintype B] {ι : B → Type}
    [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {Tag : B → Type} [∀ b, Finite (Tag b)]
    {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)}
    {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    {E : ∀ j, ArchChart (β j)}

section Home

/-- The letter tests for a smooth grade with the enumerations of its band. -/
abbrev BandVisits {b : TensorBand} {k : ℝ} {a : ThermalData k}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {w : Wire b ℓ σ}
    (u : w.Letters) (wet : w.Wet) (θ : Spin) (s : Equiv.Perm b.X)
    (g : GridW a t) (v : Smooth b.n) (D ε : ℝ) (L : ℕ) :=
  u.Visits wet θ s g v.B v.F D ε L

/-- The same wire may use different interior sheets from
the analytic lift. Use the original labels and the same two cusp ends. -/
abbrev ShiftedBandVisits {b : TensorBand} {k : ℝ} {a : ThermalData k}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {w : Wire b ℓ σ}
    (u : w.Letters) (wet : w.Wet) (θ : Spin) (s : Equiv.Perm b.X)
    (g : GridW a t) (v : Smooth b.n) (D ε : ℝ) (L : ℕ) :=
  u.ShiftedVisits wet θ s g v.B v.F D ε L

variable (b : TensorBand) [d : DecidableEq b.n] [f : Fintype b.n]

/-- Use the very same pair and flag with the enumerations of the band. -/
def inBand (v : Smooth b.n) : @Smooth b.n b.I.dec b.I.fin := by
  cases Subsingleton.elim b.I.dec d
  cases Subsingleton.elim b.I.fin f
  exact v

local notation "span" => TensorBand.span

omit [OriginalSpaceLaws] [Arena.Facts] in
private theorem realize_home {k : ℝ} {a : ThermalData k} (g : GridW a t)
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {w : Wire b ℓ σ} {wet : w.Wet}
    {u : w.Letters} {θ : Spin} {s : Equiv.Perm b.X} {D ε : ℝ} {L : ℕ}
    (v : Smooth b.n) (visits : ShiftedBandVisits u wet θ s g (inBand b v) D ε L) :
    ∃ (c : ChartCover w.M visits.π b.X)
      (tour : c.Tour t D ε L (home g v b.R) (witness b g)),
      ∀ n, ∀ᶠ (i : ℕ) in a.c.pod.b.U, tour.AtIssued s n i (w.ρ (span n) i)
        (w.shear (span n) i) w.C (evalMarkings σ (w.palette θ) (wet θ)) := by
  cases Subsingleton.elim b.I.dec d
  cases Subsingleton.elim b.I.fin f
  obtain ⟨c, hc⟩ := visits.m.realize
  exact ⟨c, visits.trip.tour hc, visits.atIssued hc⟩

end Home


/-- The selected smooth pair is read in an admitted chart near
the compact set for that chart. -/
def Located (E : ∀ j, ArchChart (β j)) (u : ∀ j, Set (T j))
    (H k : ℝ) (b : B) (v : Smooth (ι b)) : Prop :=
  ∃ l : Tag b, let j : Σ b, Tag b := ⟨b, l⟩
    ∃ x, (P j).base x ∈ u j ∧ (P j).Admits H k x ∧ v.B = (E j).B x ∧ v.F = (E j).F x

/-- Simultaneous grid bounds at one retained index. The region,
label action, marked trip and even the entire plan can vary. -/
def OnGrid (ι : B → Type) [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {k : ℝ} {a : ThermalData k} (n : ℕ) (g : GridW a t) (J e r : ℝ)
    (atChart : ∀ b, Smooth (ι b) → Prop) : Prop :=
  ∀ {R : B → ℕ → Type} (p : Plan R n), p.Fits k →
    (∀ z, bank (band ι p z) g J ≤ e / 5 * √(Real.log k)) ∧
    ∀ (v : Marks ι R) (z : B × Fin n) (θ : Spin), atChart z.1 (selected p v z θ) →
    ∀ {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
      {w : Wire (band ι p z) ℓ σ} {hw : w.Wet}
      (u : w.Letters) {D δ η : ℝ} {L : ℕ},
      ShiftedBandVisits u hw θ (labels (selected p v z θ) (p.bin z).r).toEquiv g
        (inBand (band ι p z) (selected p v z θ)) D (δ*η) L →
      Nonempty (Traversal g v r η L D δ z w hw θ)

/-- The neighbourhoods and the event are uniform in the eventual
sampling choices. The letter comparisons are made before amplification. -/
theorem issued_visits (grid : GridBounds (HodgeState.sequence a grows).K N W)
    (punctured : ∀ j, (P j).Punctured) (plays : ∀ j, (E j).Plays N)
    {s : ∀ j, Set (T j)} (hs : ∀ j, IsCompact (s j))
    {n : ℕ} {J H : ℝ} (hH : wireBound ι n J ≤ H) {e : ℝ} (he : 0 < e) :
    ∃ u : ∀ j, Set (T j), (∀ j, u j ∈ 𝓝ˢ (s j)) ∧ ∀ r > 0, ∀ᶠ i in U,
      OnGrid ι n (a := a i) (Vec.line W i 0) J e r (Located E u H (k i)) := by
  obtain ⟨u, hu, run⟩ := traversals grid punctured plays hs hH
  refine ⟨u, hu, fun r hr => ?_⟩
  filter_upwards [run r hr, marker_bank ι grid he J] with i hi hb R p hp
  refine ⟨fun z => hb p z _ rfl, ?_⟩
  intro v z θ loc ℓ σ w hw letters D δ η L visit
  obtain ⟨l, x, hx, had, hB, hF⟩ := loc
  obtain ⟨c, tour, hm⟩ := realize_home (band ι p z) (a := a i) (Vec.line W i 0)
    (d := inferInstanceAs (DecidableEq (ι z.1))) (f := inferInstanceAs (Fintype (ι z.1)))
    (u := letters) (selected p v z θ) visit
  exact hi p hp v z θ l x hx had hB hF w hw c tour hm

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
