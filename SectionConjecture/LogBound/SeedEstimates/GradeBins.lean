import SectionConjecture.LogBound.SeedEstimates.MatchedShift
import SectionConjecture.LogBound.SeedEstimates.BandTour

/-!
# A shared placement for all occurrences of a grade

Trcal 87–102 and 114–189. A bin consists of a region and a grade
at that length. Select the change of frame and the paid representative
only once per occupied bin. No marking, chart or issued wire has to
be supplied for an unused bin.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Wire.Letters Matrix
open scoped Grid Alphabet UpperHalfPlane

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n : ℕ} (p : Plan R n)
    {k : ℝ} {a : ThermalData k} {temp : Therm} (W : GridW a temp)
    (N : ℕ) (direct : Marks ι R)

/-- A representative of a used bin can supply the visits for that
bin. Repeated occurrences read that same representative. -/
theorem pay_bins
    (visit : ∀ b, Bin R b → (Spin → Smooth (ι b)) → Prop)
    (regular : ∀ θ b K q, let x := direct θ b K q
      x.Regular ∧ x.B.L < N)
    (use : ∀ z : B × Fin n, ∃ (d : GL (ι z.1) ℤ_[2]) (y : Spin → Smooth (ι z.1)),
      (∀ θ, (y θ).Regular ∧ (y θ).B.L < N) ∧
      (∀ θ, dist (recenter (selected p direct z θ) W (p.bin z).r)
        (recenter (y θ) W (p.bin z).r) ≤ 4 * Real.exp (-k/4)) ∧
      visit z.1 (p.bin z) (placed d ∘ y)) :
    ∃ (shift : ∀ b (K : Region), R b K.len → GL (ι b) ℤ_[2]) (paid : Marks ι R),
      (∀ θ b K q, let x := paid θ b K q
        x.Regular ∧ x.B.L < N) ∧
      (∀ θ b K q, dist (recenter (direct θ b K q) W K)
        (recenter (paid θ b K q) W K) ≤ 4 * Real.exp (-k/4)) ∧
      ∀ z : B × Fin n, visit z.1 (p.bin z)
        (selected p (fun θ b K q => placed (shift b K q) (paid θ b K q)) z) := by
  classical
  have all (b : B) (g : Bin R b) :
      ∃ (d : GL (ι b) ℤ_[2]) (y : Spin → Smooth (ι b)),
        (∀ θ, (y θ).Regular ∧ (y θ).B.L < N) ∧
        (∀ θ, dist (recenter (direct θ b g.r g.g) W g.r)
          (recenter (y θ) W g.r) ≤ 4 * Real.exp (-k/4)) ∧
        ((∃ j, p.bin (b, j) = g) → visit b g (placed d ∘ y)) := by
    by_cases used : ∃ j, p.bin (b, j) = g
    · obtain ⟨j, rfl⟩ := used
      obtain ⟨d, y, fits, price, walk⟩ := use (b, j)
      exact ⟨d, y, fits, price, fun _ => walk⟩
    · refine ⟨1, fun θ => direct θ b g.r g.g, fun θ => regular θ b g.r g.g, ?_,
        fun h => (used h).elim⟩
      intro θ
      rw [dist_self]
      positivity
  choose d y fits price walk using all
  exact ⟨fun b K q => d b ⟨K, q⟩, fun θ b K q => y b ⟨K, q⟩ θ,
    fun θ b K q => fits b ⟨K, q⟩ θ, fun θ b K q => price b ⟨K, q⟩ θ,
    fun z => walk z.1 (p.bin z) ⟨z.2, rfl⟩⟩


/-- A bin needs an issued wire only if the original plan selects it. -/
def Occupied (b : B) (g : Bin R b) : Prop := ∃ j, p.bin (b, j) = g

/-- Use precisely the enumerations of the plan. -/
abbrev issuedBand (ι : B → Type) [∀ b, Finite (ι b)] (b : B) (K : Region) : TensorBand :=
  { I := { α := ι b, dec := Classical.typeDecidableEq _, fin := Fintype.ofFinite _ }, R := K }

variable {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j))
    (w : ∀ b (g : Bin R b), Occupied p b g → Wire (issuedBand ι b g.r) ℓ σ)
    (u : ∀ b g h, (w b g h).Letters)

/-- The same graded wire supplies every repeated occurrence. -/
def issuedFamily : ∀ z : B × Fin n, Wire (band ι p z) ℓ σ :=
  fun z => w z.1 (p.bin z) ⟨z.2, rfl⟩

/-- Pass from one issued tour for each occupied bin to the exact
flags, labels and tours of the measured page. -/
theorem pay_tours {D : ℝ} {L det : ℕ}
    (regular : ∀ θ b K q, let x := direct θ b K q
      x.Regular ∧ x.B.L < N)
    (use : ∀ b g (h : Occupied p b g), ∃ (d : GL (ι b) ℤ_[2]) (y : Spin → Smooth (ι b)),
      (∀ θ, (y θ).Regular ∧ (y θ).B.L < N) ∧
      (∀ θ, dist (recenter (direct θ b g.r g.g) W g.r)
        (recenter (y θ) W g.r) ≤ 4 * Real.exp (-k/4)) ∧
      ∀ wet, let x := placed d ∘ y
        (u b g h).TourAt wet k temp.width D L det N
          (fun θ => inBand (issuedBand ι b g.r) (x θ))
          (fun θ => (labels (x θ) g.r).toEquiv)
          (fun θ => ChartStart E V b (x θ))) :
    ∃ (shift : ∀ b (K : Region), R b K.len → GL (ι b) ℤ_[2]) (paid : Marks ι R),
      (∀ θ b K q, let x := paid θ b K q
        x.Regular ∧ x.B.L < N) ∧
      (∀ θ b K q, dist (recenter (direct θ b K q) W K)
        (recenter (paid θ b K q) W K) ≤ 4 * Real.exp (-k/4)) ∧
      ∀ (z : B × Fin n) (wet : (issuedFamily p w z).Wet),
        let x := selected p (fun θ b K q => placed (shift b K q) (paid θ b K q)) z
        (u z.1 (p.bin z) ⟨z.2, rfl⟩).TourAt wet k temp.width D L det N
          (fun θ => inBand (band ι p z) (x θ))
          (fun θ => (labels (x θ) (p.bin z).r).toEquiv)
          (fun θ => ChartStart E V z.1 (x θ)) := by
  let visit (b) (g : Bin R b) (x : Spin → Smooth (ι b)) : Prop :=
    ∀ (h : Occupied p b g) wet, (u b g h).TourAt wet k temp.width D L det N
      (fun θ => inBand (issuedBand ι b g.r) (x θ))
      (fun θ => (labels (x θ) g.r).toEquiv) (fun θ => ChartStart E V b (x θ))
  obtain ⟨d, y, fits, price, walk⟩ := pay_bins p W N direct visit regular (by
    intro z
    obtain ⟨d, y, fits, pay, tours⟩ := use z.1 (p.bin z) ⟨z.2, rfl⟩
    exact ⟨d, y, fits, pay, fun _ => tours⟩)
  exact ⟨d, y, fits, price, fun z => walk z ⟨z.2, rfl⟩⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
