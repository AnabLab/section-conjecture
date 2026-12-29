import SectionConjecture.LogBound.SeedEstimates.IssuedVisits
import SectionConjecture.LogBound.SeedEstimates.PeriodTour

/-!
# From a marked scalar trip to the two traversal tests

Trcal 114–189, 275–312. The position and the grades can be
chosen after the event on the grid. Restrict that event to the
original compact set and keep the actual markings of the scalar
pages in the path comparison.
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

local notation "span" => Transport.TensorBand.span

open MumfordTate.Spec

private abbrev refState (b : TensorBand) {k : ℝ} {a : ThermalData k} (g : GridW a t)
    (v : Smooth b.n) := lamp b v.B g v.F

/-- A sampled trip at the pair in the finite ordering of the band. -/
abbrev BandTrip {b : TensorBand} {k : ℝ} {a : ThermalData k}
    {U : TopologicalSpace.Opens ℂ} {π : ℍ → U} {S : Bottom} {M : MarkedChart S}
    (m : MarkedLine M π b) (g : GridW a t) (v : Smooth b.n) (D ε : ℝ) (L : ℕ) :=
  m.Trip v.B g v.F D ε L

section Home

variable (b : TensorBand) [d : DecidableEq b.n] [f : Fintype b.n]

omit [OriginalSpaceLaws] [Arena.Facts] in
private theorem scalar_home {k : ℝ} {a : ThermalData k} (g : GridW a t)
    (v : Smooth b.n) :
    refState b g (inBand b v) = home g v b.R := by
  cases Subsingleton.elim b.I.dec d
  cases Subsingleton.elim b.I.fin f
  exact lamp_eq_home v g

end Home

/-- Apply the endpoint bounds and the sampled comparison of the period
trip on a single grid. The scalar path can be any convergent path of
the chart with the displayed sample labels at every replica count. -/
theorem scalar_traversals (grid : GridBounds (HodgeState.sequence a grows).K N W)
    (punctured : ∀ j, (P j).Punctured) (plays : ∀ j, (E j).Plays N)
    {s : ∀ j, Set (T j)} (hs : ∀ j, IsCompact (s j))
    {n : ℕ} {J H : ℝ} (hH : wireBound ι n J ≤ H) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in U,
      let a₀ := a i
      let g : GridW a₀ t := Vec.line W i 0
      ∀ {R : B → ℕ → Type} (p : Plan R n), p.Fits (k i) →
      ∀ (v : Marks ι R) (z : B × Fin n) (θ : Spin),
        let x := selected p v z θ
        Located E s H (k i) z.1 x →
        let b := band ι p z
        let y := inBand b x
        ∀ {Q : Pool} {o : Extras} {d : ℕ} (path : MarkedPath.Family Q o d b)
          {σ : qbar →+* ℂ} {scale : Bool → ℝ} (wet : MarkedPath.Converges path σ scale)
          {V : TopologicalSpace.Opens ℂ} {π : ℍ → V} {S : Bottom} {M : MarkedChart S}
          {m : MarkedLine M π b} {D δ η : ℝ} {L : ℕ}
          (trip : BandTrip m g y D (δ * η) L),
          (∀ n, ∀ᶠ (j : ℕ) in a₀.c.pod.b.U,
            trip.Sample (labels x (p.bin z).r).toEquiv n j (path (span n) j)
              (evalMarkings σ (Q.tint scale θ) (wet θ (span n) j))) →
          Nonempty (HodgeState.Traversal (p := p) g v r η L D δ z path wet θ) := by
  choose u hu bound using fun j => grid_endpoints grid (punctured j) (plays j) (hs j) H
  filter_upwards [eventually_all.mpr (fun j => bound j r hr)] with i hi
  intro a₀ g R p hp v z θ x loc b y Q o d path σ scale wet V π S M m D δ η L trip sample
  obtain ⟨l, pt, hit, had, hB, hF⟩ := loc
  have hk : 1 ≤ k i := one_le_two.trans (a i).c.large
  have hK := (wireWidth (ι := ι) (J := J) hk hp z).trans
    (mul_le_mul_of_nonneg_right hH (Real.log_nonneg hk))
  obtain ⟨lo, up⟩ := hi ⟨z.1, l⟩ (p.bin z).r hK pt
    (subset_of_mem_nhdsSet (hu ⟨z.1, l⟩) hit) had x hB hF
  obtain ⟨q, hq⟩ := trip.circuit (scalar_home b g (d := inferInstanceAs (DecidableEq (ι z.1)))
    (f := inferInstanceAs (Fintype (ι z.1))) x) σ (labels x (p.bin z).r).toEquiv
    η path wet θ sample
  exact ⟨⟨lo, up, q, hq⟩⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
