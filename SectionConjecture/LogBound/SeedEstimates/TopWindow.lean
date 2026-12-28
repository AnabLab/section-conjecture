import SectionConjecture.LogBound.SeedEstimates.WindowSource
import SectionConjecture.LogBound.SeedEstimates.SaturatedCentre
import SectionConjecture.LogBound.JointPlan.Centres.DisplacedGrading

/-!
# The flag of the top vertex through zero

For #2721, trmark 122–161 and Addendum, Proposition `prop:moving`. The fixed table
change factors as numbering the Betti coordinates followed by the marked basis change.
The analytic frame describes the same top flag throughout the small disk.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid PadCalculus
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape push pull std Shows Fits)
open SectionConjecture.LogBound.JointPlan.Centres
open SectionConjecture.LogBound.JointPlan.Centres.TableTapes (column_val)
open SectionConjecture.LogBound.Active.Stage (test)
open SectionConjecture.LogBound.ScalarCopy.Labels (columns)
open Transport OrientationData Filter Topology
open FlagInterpolation (push_mul)

variable {R P ι : Type} [CommRing R] [Tangent.Current]
variable [Finite ι] {D : Bare R P ι} {d : Plan D.φ D.root.n D.root.shot D.root.flag}

namespace Bare.Window

variable (w : D.Window d)

/-- Pinned slot in original Betti coordinates. Install this function by atIndex at the
actual root of d.tree. The same slot is used on the rim and at zero. -/
def topFlag [M : World] [Arith M] [IndexWorld M] [Fintype (columns D.root.n).E]
    (ρ : ℕ → P) (i : ★ℕ) (z : ★ℂ) : Tape (★ℂ) (columns D.root.n).E :=
  asFlt ℂ (columns D.root.n).E ✧(push (MatrixApprox.basisMap ℂ w.order)
    (push (w.Ψ (ρ i) z) (std w.deg)))

/-- Read this top flag in table coordinates at an arbitrary internal parameter. -/
private theorem changed (ρ : ℕ → P) :
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype (columns D.root.n).E] (i : ★ℕ) (z : ★ℂ),
      push (asGL ℂ (columns D.root.n).E ✧(w.b)).val (w.topFlag ρ i z) =
        asFlt ℂ (columns D.root.n).E ✧(push w.change (push (w.Ψ (ρ i) z) (std w.deg))) := by
  eventually M =>
  intro _ _ i z
  unfold topFlag
  rw [‡(column_val (Z := D.root.n) w.b), ‡(asFlt_push ℂ)]
  congr 1
  unfold columns
  transfer +merge
  rw [change, push_mul]

/-- The actual display at zero and one analytic frame on the whole disk. -/
theorem top (ρ : ℕ → P) (retained : Set ℕ) (eA eD : ℕ → Tape ℂ D.root.n)
    (h : ∀ l ∈ retained, w.Ordinary (ρ l) (eA l) (eD l)) :
    ∀ᵂ M, ∀ [IndexWorld M] [Fintype (columns D.root.n).E] (i : ★ℕ), test retained i →
      let J := (columns D.root.n).E
      let b := asGL ℂ J ✧(w.b)
      let B := asMat ℂ J (Fin w.m) (tableChange (Z := D.root.n) w.change)
      let A₀ := asFlt ℂ J ✧(eA i)
      push b.val (w.topFlag ρ i 0) = A₀ ∧ Function.Bijective B.mulVecLin ∧
      ∀ {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
        ∃ A : AnalyticFrame p (Fin w.m), A.d = w.deg ∧
          (∀ z, InSmallDisc p z → push B (A.F z) = push b.val (w.topFlag ρ i z)) ∧
          push B (A.F 0) = A₀ := by
  let : Nonempty P := ⟨ρ 0⟩
  have a := AnalyticFrame.of_saturated_family (Z := D.root.n) w.hr w.hC w.bounds w.F
    w.shows ρ retained (fun l hl => (h l hl).1) eA w.change w.change_bijective
    (fun l hl => (h l hl).2.2.2.2.2)
  have b := tableChange_bijective (Z := D.root.n) w.change w.change_bijective
  have c := tableChange_push (Z := D.root.n) w.change w.deg w.Ψ
  have f := w.changed ρ
  eventually M =>
  intro _ _ i hi
  refine ⟨?_, by apply ‡b, ?_⟩
  · rw [‡f i 0]
    congr 1
    unfold test at hi
    lin_transfer [hi]
    intros
    exact (h _ (by assumption)).2.2.2.2.1
  · intro p _ low
    obtain ⟨A, hd, ha, h₀⟩ := ‡a low i hi
    refine ⟨A, hd, fun z hz => ?_, h₀⟩
    rw [ha z hz, ‡c, ‡f]
    congr 1
    unfold columns
    transfer +merge
    rfl

end Bare.Window
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
