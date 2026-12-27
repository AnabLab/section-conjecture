import SectionConjecture.LogBound.SeedEstimates.GridEndpoints

/-!
# Endpoint estimates for the actual traversal in each issued wire

Trcal 114–189. Choose the neighbourhoods before the tolerance.
After the height is large enough, use any of the prescribed charts
for the selected smooth grade. Only the tour and the identification
with the gate at its sampled pages remain as traversal inputs.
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

/-- At every issued position, install both endpoint inequalities for
the tour. The chart, angular marking, region and wire at that position
can all vary after the common event. -/
theorem traversals (grid : GridBounds (HodgeState.sequence a grows).K N W)
    (punctured : ∀ j, (P j).Punctured) (plays : ∀ j, (E j).Plays N)
    {s : ∀ j, Set (T j)} (hs : ∀ j, IsCompact (s j))
    {n : ℕ} {J H : ℝ} (hH : wireBound ι n J ≤ H) :
    ∃ u : ∀ j, Set (T j), (∀ j, u j ∈ 𝓝ˢ (s j)) ∧ ∀ r > 0, ∀ᶠ i in U,
      let a₀ := a i
      let g : GridW a₀ t := Vec.line W i 0
      ∀ {R : B → ℕ → Type} (p : Plan R n), p.Fits (k i) →
      ∀ (v : Marks ι R) (z : B × Fin n) (θ : Spin) (l : Tag z.1),
        let j : Σ b, Tag b := ⟨z.1, l⟩
        ∀ x, (P j).base x ∈ u j → (P j).Admits H (k i) x →
        (selected p v z θ).B = (E j).B x → (selected p v z θ).F = (E j).F x →
        ∀ {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
          (w : Wire (band ι p z) ℓ σ) (hw : w.Wet)
          {V : TopologicalSpace.Opens ℂ} {π : ℍ → V}
          (c : ChartCover w.M π (p.M ι z)) {D δ η : ℝ} {L : ℕ}
          (tour : c.Tour t D (δ*η) L
            (home g (selected p v z θ) (p.bin z).r) (witness (band ι p z) g)),
          (∀ m, ∀ᶠ (h : ℕ) in a₀.c.pod.b.U,
            tour.AtIssued (labels (selected p v z θ) (p.bin z).r).toEquiv m h
              (w.ρ (span m) h) (w.shear (span m) h) w.C (evalMarkings σ (w.palette θ) (hw θ))) →
          Nonempty (Traversal g v r η L D δ z w hw θ) := by
  choose u hu bound using fun j => grid_endpoints grid (punctured j) (plays j) (hs j) H
  refine ⟨u, hu, fun r hr => ?_⟩
  filter_upwards [eventually_all.mpr (fun j => bound j r hr)] with i hi
  intro a₀ g R p hp v z θ l j x hx had hB hF ℓ σ w hw V π c D δ η L tour atGate
  have hk : 1 ≤ k i := one_le_two.trans (a i).c.large
  have hK := (wireWidth (ι := ι) (J := J) hk hp z).trans
    (mul_le_mul_of_nonneg_right hH (Real.log_nonneg hk))
  obtain ⟨low, high⟩ := hi j (p.bin z).r hK x hx had (selected p v z θ) hB hF
  exact ⟨⟨low, high, V, π, c, tour, atGate⟩⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
