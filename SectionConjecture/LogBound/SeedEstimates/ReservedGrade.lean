import SectionConjecture.LogBound.SeedEstimates.GradeBins

/-!
# The measured tour on a paid grade

Trmark 187–220 and trcal 114–189, 238–258. The selected grade
uses the original chart family. The initial coordinate comes from
the same landing as the horizontal return. Keep the bounds through
the change from that return to the tour of the measured page.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Wire.Letters HodgeState Real Matrix
open scoped Grid Alphabet UpperHalfPlane

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j))
    (b : B) {K : Region} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire ⟨Groups.FI.of (ι b), K⟩ ℓ σ} (u : w.Letters) (wet : w.Wet)
    {Z : Tag b → Type} (c : ∀ l : Tag b, ShearRoutes (β ⟨b, l⟩).gen (Z l))
    (U : ∀ l : Tag b, Set (T ⟨b, l⟩))
    {k : ℝ} {a : ThermalData k} {temp : Therm} (W : GridW a temp)
    {H H₀ u₀ t₀ C D D₀ r M : ℝ} {L N n n₀ C₀ det : ℕ}

theorem reserved_grade (issued : w.Issued k H H₀ u₀ t₀ C n n₀ C₀)
    (cut : 0 ≤ k ∧ 4 * exp (-(u₀ * k)) ≤ r)
    (charge : C ≤ D) (large : D₀ ≤ D) (jets : 1 ≤ w.C)
    (size : (C₀ : ℝ) ≤ D) (len : 2 * n₀ + 1 ≤ L)
    (first : u.row 0 = 1) (start : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (middle : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0)
    (closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1)
    (punctured : ∀ j, (P j).Punctured) (plays : ∀ j, (E j).Plays N)
    (bound : radius (Groups.FI.of (ι b)) temp.width M ≤ D)
    (columns : ∀ (l : Tag b) y, y ∈ (P ⟨b, l⟩).landing → (P ⟨b, l⟩).base y ∈ U l →
      ∀ i, FrameBound ((E ⟨b, l⟩).B y) ((E ⟨b, l⟩).F y)
        ((β ⟨b, l⟩).gen.note ((c l).name i) y) M)
    (direct : Spin → Smooth (ι b))
    (matched : ∃ (d : GL (ι b) ℤ_[2]) (v : Spin → Smooth (ι b)),
      (∀ z, (v z).Regular ∧ (v z).B.L < N) ∧
      (∀ z, dist (recenter (direct z) W K) (recenter (v z) W K) ≤ 4 * exp (-k/4)) ∧
      u.OnReserved wet (c := c) (fun l : Tag b => E ⟨b, l⟩) (placed d ∘ v)
        (fun z => (labels (placed d (v z)) K).toEquiv)
        (fun l => V ⟨b, l⟩ ∩ U l) det D₀ r) :
    ∃ (d : GL (ι b) ℤ_[2]) (v : Spin → Smooth (ι b)),
      (∀ z, (v z).Regular ∧ (v z).B.L < N) ∧
      (∀ z, dist (recenter (direct z) W K) (recenter (v z) W K) ≤ 4 * exp (-k/4)) ∧
      ∀ wet, let x := placed d ∘ v
        u.TourAt wet k temp.width D L det N x
          (fun θ => (labels (x θ) K).toEquiv) (fun θ => ChartStart E V b (x θ)) := by
  obtain ⟨d, v, fits, price, visits⟩ := matched
  refine ⟨d, v, fits, price, fun _ => ?_⟩
  exact tour_of_reserved u wet (c := c) (fun l : Tag b => E ⟨b, l⟩)
    (placed d ∘ v) (fun z => (labels (placed d (v z)) K).toEquiv)
    (fun z => ChartStart E V b (placed d (v z))) issued cut charge large jets size len
    first start arc middle closed (fun l => punctured ⟨b, l⟩) (fun l => plays ⟨b, l⟩)
    bound (fun l => V ⟨b, l⟩ ∩ U l) (fun l y hy mem => columns l y hy mem.2)
    (fun _ l y mem pair flag => ⟨l, y, mem.1, rfl, rfl, pair, flag⟩) visits

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
