import SectionConjecture.LogBound.SeedEstimates.OrdinaryBand
import SectionConjecture.LogBound.SeedEstimates.LetterTable

/-!
# Pay an occupied grade with its issued column table

Trcal 114–189 and 238–258. An individual occupied bin only needs the
charts used for its expression. Embed their starting readings into
the common family. The two page permutations are written with the
same letter table before reading the visits.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Wire.Letters HodgeState Real Matrix
open scoped Grid Alphabet UpperHalfPlane

variable {I : Type} [DecidableEq I] [Fintype I] {k : ℝ} {a : ThermalData k} {temp : Therm}
    (W : GridW a temp) (ℓ : PrescribedBranch ℂ) (σ : qbar →+* ℂ)
    (H H₀ u₀ t₀ C D : ℝ) (n n₀ C₀ h depth L det N : ℕ)
    (K : Region) (direct : Spin → Smooth I)
    (initial : Smooth I → TopologicalSpace.Opens ℂ → ℂ → Prop)

/-- The individual input of `pay_page`, including the same wire for
its numerical bounds, the archimedean reading, and the tour. -/
def PaidGrade : Prop :=
  ∃ (w : Wire ⟨Groups.FI.of I, K⟩ ℓ σ) (u : w.Letters),
    Nonempty (w.Issued k H H₀ u₀ t₀ C n n₀ C₀) ∧ w.S.C.holes.card ≤ h ∧ depth ≤ w.C ∧
    ∃ (d : GL I ℤ_[2]) (v : Spin → Smooth I),
      (∀ z, (v z).Regular ∧ (v z).B.L < N) ∧
      (∀ z, dist (recenter (direct z) W K) (recenter (v z) W K) ≤ 4 * exp (-k/4)) ∧
      ∀ wet, let x := placed d ∘ v
        u.TourAt wet k temp.width D L det N x
          (fun θ => (labels (x θ) K).toEquiv) (fun θ => initial (x θ))

variable {ℓ σ H H₀ u₀ t₀ C D n n₀ C₀ h depth L det N K}
    {w : Wire ⟨Groups.FI.of I, K⟩ ℓ σ} (r : LetterTable ⟨Groups.FI.of I, K⟩ w.M.G w.r.n)
    (wet : w.Wet) {J : Type} {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {B : MarkedBlock P I} (E : ArchChart B) {Z : J → Type}
    (c : ∀ j, ShearRoutes B.gen (Z j)) (V : J → Set T)
    {D₀ δ M : ℝ}

/-- Use the local chart of this grade at every visited tag. The maps
from its marks to the common starting predicate do not depend on the
wire phases. -/
theorem PaidGrade.of_table
    (issued : w.Issued k H H₀ u₀ t₀ C n n₀ C₀)
    (holes : w.S.C.holes.card ≤ h) (deep : depth ≤ w.C)
    (cut : 0 ≤ k ∧ 4 * exp (-(u₀ * k)) ≤ δ)
    (charge : C ≤ D) (large : D₀ ≤ D) (jets : 1 ≤ w.C)
    (size : (C₀ : ℝ) ≤ D) (len : 2 * n₀ + 1 ≤ L)
    (start : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (middle : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0)
    (closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1)
    (punctured : P.Punctured) (plays : E.Plays N)
    (bound : radius (Groups.FI.of I) temp.width M ≤ D)
    (columns : ∀ j y, y ∈ P.landing → P.base y ∈ V j →
      ∀ i, FrameBound (E.B y) (E.F y) (B.gen.note ((c j).name i) y) M)
    (entry : ∀ j y, P.base y ∈ V j → ∀ v : Smooth I, v.B = E.B y → v.F = E.F y →
      initial v (P.U (P.base y)) (P.z y))
    (matched : ∃ (d : GL I ℤ_[2]) (v : Spin → Smooth I),
      (∀ z, (v z).Regular ∧ (v z).B.L < N) ∧
      (∀ z, dist (recenter (direct z) W K) (recenter (v z) W K) ≤ 4 * exp (-k/4)) ∧
      (LetterTable.letters w r).OnReserved wet (B := fun _ : J => B) (c := c)
        (fun _ => E) (placed d ∘ v) (fun z => (labels (placed d (v z)) K).toEquiv)
        V det D₀ δ) :
    PaidGrade W ℓ σ H H₀ u₀ t₀ C D n n₀ C₀ h depth L det N K direct initial := by
  obtain ⟨d, v, fits, price, visits⟩ := matched
  have paid := LetterTable.issued w r issued
  refine ⟨LetterTable.write w r, LetterTable.letters w r, ⟨paid⟩, holes, deep,
    d, v, fits, price, fun _ => ?_⟩
  exact tour_of_reserved (LetterTable.letters w r) wet (B := fun _ : J => B) (c := c)
    (fun _ => E) (placed d ∘ v) (fun z => (labels (placed d (v z)) K).toEquiv)
    (fun z => initial (placed d (v z))) paid cut charge large jets size len
    (LetterTable.at_start w r) start arc middle closed (fun _ => punctured)
    (fun _ => plays) bound V columns (fun _ j y hy => entry j y hy _) visits

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
