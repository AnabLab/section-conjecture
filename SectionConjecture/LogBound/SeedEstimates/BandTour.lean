import SectionConjecture.LogBound.SeedEstimates.IssuedRoute
import SectionConjecture.LogBound.SeedEstimates.AuxiliaryColumns
import SectionConjecture.LogBound.SeedEstimates.ChartBand

/-!
# From the ordinary compact pieces to a tour in the selected band

Trmark 164–182 and trcal 114–189, 207–312. Reserve the auxiliary columns
before the choice of a plan. For the selected wire intersect that open
condition with the neighbourhood required by the very same grid.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open Real Filter Topology
open scoped Grid Alphabet UpperHalfPlane

namespace Wire.Letters

/-- The routes use the band enumerations, independently of the
enumeration in the ordinary chart. -/
abbrev BandRoutes (b : TensorBand) {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    (X : BandBlock b P) (Z : Type) := ShearRoutes X.gen Z

/-- Column bound with the same convention for the finite index. -/
def BandColumns (b : TensorBand) {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {X : BandBlock b P} (E : BandChart b X) {Z : Type} (c : BandRoutes b X Z)
    (U : Set T) (M : ℝ) : Prop :=
  ∀ y ∈ P.landing, P.base y ∈ U → ∀ i, FrameBound (E.B y) (E.F y) (X.gen.note (c.name i) y) M

/-- Use the compact chart data with the finite index of the band.
The bound and all neighbourhoods are independent of the region,
including its length, location and multiplicity in the plan. -/
theorem reserve_band_columns (I : Groups.FI) {J : Type} [Finite J]
    {T : J → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {B : ∀ j, MarkedBlock (P j) I.α}
    (E : ∀ j, ArchChart (B j)) (K : ∀ j, Set (T j))
    {Z : J → Type} (c : ∀ j, ShearRoutes (B j).gen (Z j))
    (plays : ∀ j, ∃ n, (E j).Plays n) (compact : ∀ j, IsCompact (K j)) :
    ∃ (M : ℝ) (U : ∀ j, Set (T j)), 0 ≤ M ∧ (∀ j, U j ∈ 𝓝ˢ (K j)) ∧
      ∀ (A : Region) j, BandColumns ⟨I, A⟩ (E j) (c j) (U j) M := by
  obtain ⟨M, U, nonneg, mem, columns⟩ :=
    reserve_columns E K (fun j => (c j).name) plays compact
  exact ⟨M, U, nonneg, mem, fun _ j => columns j⟩

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    (E : ∀ j, ArchChart (β j))
    {R : B → ℕ → Type} {n : ℕ} (p : Plan R n) (z : B × Fin n)

variable {Z : Tag z.1 → Type} (c : ∀ l, BandRoutes (band ι p z) (inBandBlock (band ι p z) (β ⟨z.1, l⟩)) (Z l))
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} {w : Wire (band ι p z) ℓ σ}
    (u : w.Letters) (wet : w.Wet)
    {k width H H₀ u₀ t₀ C D D₀ r M : ℝ} {L N m n₀ C₀ Ddet : ℕ}
    (V : ∀ j, Set (T j)) (U : ∀ l, Set (T ⟨z.1, l⟩))
    (x : Spin → Smooth (ι z.1)) (perm : Spin → Equiv.Perm (band ι p z).X)

/-- Membership is tested in the intersection on the original base.
The ordered vertices, shifts, sheet labels, and initial marking are
those actually supplied at the angle under consideration. -/
theorem tour_at_band
    (issued : w.Issued k H H₀ u₀ t₀ C m n₀ C₀)
    (cut : 0 ≤ k ∧ 4 * exp (-(u₀ * k)) ≤ r)
    (charge : C ≤ D) (large : D₀ ≤ D) (jets : 1 ≤ w.C)
    (size : (C₀ : ℝ) ≤ D) (len : 2 * n₀ + 1 ≤ L)
    (first : u.row 0 = 1) (start : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (middle : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0)
    (closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1)
    (punctured : ∀ j, (P j).Punctured) (plays : ∀ j, (E j).Plays N)
    (bound : radius (band ι p z).I width M ≤ D)
    (columns : ∀ l, BandColumns (band ι p z) (inBandChart (band ι p z) (E ⟨z.1, l⟩)) (c l) (U l) M)
    (visits : u.OnReserved wet (c := c)
      (fun l : Tag z.1 => inBandChart (band ι p z) (E ⟨z.1, l⟩))
      (fun ψ => inBand (band ι p z) (x ψ)) perm
      (fun l => V ⟨z.1, l⟩ ∩ U l) Ddet D₀ r) :
    u.TourAt wet k width D L Ddet N (fun ψ => inBand (band ι p z) (x ψ)) perm
      (fun ψ => ChartStart E V z.1 (x ψ)) :=
  tour_of_reserved u wet
    (fun l : Tag z.1 => inBandChart (band ι p z) (E ⟨z.1, l⟩))
    (fun ψ => inBand (band ι p z) (x ψ)) perm
    (fun ψ => ChartStart E V z.1 (x ψ)) issued cut charge large jets size len
    first start arc middle closed (fun l => punctured ⟨z.1, l⟩)
    (fun l => inBandChart_plays (band ι p z) _ (plays ⟨z.1, l⟩)) bound (fun l => V ⟨z.1, l⟩ ∩ U l)
    (fun l y hy mem => columns l y hy mem.2)
    (fun ψ l y mem hB hF => chartStart_at_band E V p z (x ψ) l y mem.1 ⟨hB, hF⟩)
    visits

end Wire.Letters
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
