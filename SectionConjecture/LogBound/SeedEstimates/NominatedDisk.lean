import SectionConjecture.LogBound.SeedEstimates.ColumnWindow
import SectionConjecture.LogBound.SeedEstimates.WindowSource
import SectionConjecture.LogBound.JointPlan.Centres.DisplacedGrading

/-!
# The moving disk on the nominated columns

At a retained marked centre the ordinary bases come from one source
before the final restriction. Apply the analytic realization on those
columns and carry the dormant grading through the same fixed change.
The two raw tapes here include the cold and kernel columns.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid PadCalculus
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape push std)
open JointPlan.Centres JointPlan.Centres.WireSide
open Active.Stage (test)
open ScalarCopy.Labels (columns)
open Transport OrientationData

variable {R P ι : Type} [CommRing R] [Tangent.Current] [Finite ι] {D : Bare R P ι}
    {d : Plan D.φ D.root.n D.root.shot D.root.flag} (w : D.Window d)

/-- The same centre, Betti change and unquotiented moving summand give
the analytic reading on the puncture and both nominated flags at zero. -/
theorem nominated_disk (hs : w.Specializes)
    (read : P → ℂ → Tape ℂ D.root.n)
    (hr : ∀ p ∈ w.W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < w.r →
      read p z = push (basisMap ℂ w.order) (push (w.Ψ p z) (std w.deg)))
    (ρ : ℕ → P) (retained : Set ℕ)
    {I X O : FI} {h t r : ℕ} {M : ℕ → Matrices D.root.n I X O h t r}
    (source : ∀ l ∈ retained, w.Source (ρ l) (M l)) (q : ∀ l, RawBlocks (M l)) :
    letI : Nonempty P := ⟨ρ 0⟩
    ∀ᵂ U, ∀ [IndexWorld U] [Fintype (columns D.root.n).E]
      {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p → ∀ i : ★ℕ, test retained i →
      let J := (columns D.root.n).E
      let b := asGL ℂ J ✧(w.b)
      let H := asGL ℂ J ✧((D.root.shot (ρ i)).H)
      Casts H w.N ∧ quiescent (b * H * b⁻¹) = asFlt ℂ J ✧((q i).dormantMoving) ∧
        ∃ A : AnalyticFrame p J,
          A.F 0 = asFlt ℂ J ✧((q i).activeMoving) ∧
          ∀ z, z ≠ 0 → InSmallDisc p z →
            A.F z = asFlt ℂ J ✧(push w.b.val (read (ρ i) z)) := by
  let : Nonempty P := ⟨ρ 0⟩
  have ho l (hl : l ∈ retained) := w.ordinary hs (source l hl) (q l)
  have hd := TableTapes.displaced_dormant (Z := D.root.n) w.b (fun l => D.root.shot (ρ l))
    (fun l => (q l).dormantMoving) retained w.N (fun l hl => w.hodge _ (ho l hl).1)
    (fun l hl => (ho l hl).2.2.2.1)
  have ha := AnalyticFrame.of_column_window (Z := D.root.n) w.hr w.bounds w.order read
    (fun y => (D.root.shot y).P.val) (fun y => D.root.flag ℂ (D.φ y)) hr
    (fun y hy => (hs y hy).2) w.b.val (mbij_gl w.b) ρ retained (fun l hl => (ho l hl).1)
  eventually U =>
  intro _ _ p _ low i hi
  obtain ⟨hc, _, hg⟩ := ‡hd i hi
  obtain ⟨A, hA, he⟩ := ‡ha low i hi
  refine ⟨hc, hg, A, hA.trans ?_, he⟩
  congr 1
  unfold test at hi
  lin_transfer [hi]
  intros
  exact (ho _ (by assumption)).2.2.1.symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Bare.Window
