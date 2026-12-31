import SectionConjecture.LogBound.SeedEstimates.ShiftedTraversal
import SectionConjecture.LogBound.TateSeeds.TateSeat
import SectionConjecture.LogBound.TateSeeds.TateVertical

/-!
# The scalar traversal at its selected spin

Trcal 114–189. Keep the endpoint charts fixed before selecting the
thermal index. The restriction to the cusp retains only the second
angle. At that angle use the trip for the actual columns and rows,
then recover both sectors of the signal at the original spin.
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

open MumfordTate.Spec BoundaryCosts.Physical CuspRoute

/-- Convert the trip obtained at a measured visit to the rendered path
of the selected mark. The visit uses the very same permutation, pairing,
flags, and action of the rows. The finite chart family for the endpoint
bound may be specified independently of the choice of visit. -/
theorem render_visits (grid : GridBounds (HodgeState.sequence a grows).K N W)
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
        ∀ {Q : Pool} {o : Extras} {d : ℕ} (path : CuspPath.Family Q o d b)
          {σ : qbar →+* ℂ} {scale : Bool → ℝ}
          (w : CuspRoute Unit)
          (rows : Rows b w)
          (issued : ∀ l i, (path l i).toCuspRoute = w.labels (rows.ρ l i) (rows.shear l i))
          (conv : MarkedPath.Converges (CuspPath.paths path) σ scale)
          {D δ η : ℝ} {L : ℕ},
          Nonempty (TateVisits (b := b) w
            (markedAt (w.wet_of_labels issued conv) (θ false)) rows.ρ rows.shear
            (labels x (p.bin z).r).toEquiv g y D (δ*η) L) →
          Nonempty (Rendered (p := p) g v r η L D δ z (CuspPath.signal path σ scale) θ) := by
  filter_upwards [shifted_traversals grid punctured plays hs hH hr] with i use
  intro a₀ g R p hp v z θ x loc b y Q o d path σ scale w rows issued conv D δ η L visit
  obtain ⟨trip⟩ := visit
  exact use p hp v z θ loc path w rows.ρ rows.shear issued
    (w.wet_of_labels issued conv (θ false)) trip

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
