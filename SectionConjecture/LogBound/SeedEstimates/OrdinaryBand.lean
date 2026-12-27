import SectionConjecture.LogBound.SeedEstimates.GradeBins

/-!
# Use the issued enumeration on the occupied band

Trcal 114–189, 207–312. The presentation on the tensor product
and the selected band can use different finite type instances.
Transport the entire issued wire, including its letters, jet count,
markings, tour and change of home in one step.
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

variable {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {k : ℝ} {temp : Therm}
    {D H c t M D₁ : ℝ} {m n₀ jets h L det N : ℕ}
    (b : TensorBand) [e : DecidableEq b.n] [f : Fintype b.n]

local notation "ord" => TensorBand.mk (Groups.FI.of b.n) b.R

theorem ordinary_band
    (initial : Smooth b.n → TopologicalSpace.Opens ℂ → ℂ → Prop)
    (w : Wire (ord) ℓ σ) (u : w.Letters) (issued : w.Issued k D H c t M m n₀ jets)
    (holes : w.S.C.holes.card ≤ h) (d : GL b.n ℤ_[2]) (v : Spin → Smooth b.n)
    (tours : ∀ wet, let x := placed d ∘ v
      u.TourAt wet k temp.width D₁ L det N x
        (fun θ => (labels (x θ) b.R).toEquiv) (fun θ => initial (x θ))) :
    ∃ (w' : Wire b ℓ σ) (u' : w'.Letters), Nonempty (w'.Issued k D H c t M m n₀ jets) ∧
      w'.S.C.holes.card ≤ h ∧ w'.C = w.C ∧
      ∀ wet, let x := placed d ∘ v
        u'.TourAt wet k temp.width D₁ L det N (fun θ => inBand b (x θ))
          (fun θ => (labels (x θ) b.R).toEquiv) (fun θ => initial (x θ)) := by
  cases Subsingleton.elim b.I.dec e
  cases Subsingleton.elim b.I.fin f
  exact ⟨w, u, ⟨issued⟩, holes, rfl, tours⟩


section Page

variable {B : Type} {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n : ℕ} (p : Plan R n)
    {a : ThermalData k} (W : GridW a temp)
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j))

/-- Issue the measured page from its occupied grades. The costs,
letters and depth bound all refer to the very same family. -/
theorem pay_page {depth : ℕ} (direct : Marks ι R)
    (regular : ∀ θ b K q, let x := direct θ b K q
      x.Regular ∧ x.B.L < N)
    (use : ∀ b (g : Bin R b), Occupied p b g →
      ∃ (w : Wire ⟨Groups.FI.of (ι b), g.r⟩ ℓ σ) (u : w.Letters),
        Nonempty (w.Issued k D H c t M m n₀ jets) ∧ w.S.C.holes.card ≤ h ∧ depth ≤ w.C ∧
        ∃ (d : GL (ι b) ℤ_[2]) (y : Spin → Smooth (ι b)),
          (∀ θ, (y θ).Regular ∧ (y θ).B.L < N) ∧
          (∀ θ, dist (recenter (direct θ b g.r g.g) W g.r)
            (recenter (y θ) W g.r) ≤ 4 * Real.exp (-k/4)) ∧
          ∀ wet, let x := placed d ∘ y
            u.TourAt wet k temp.width D₁ L det N x
              (fun θ => (labels (x θ) g.r).toEquiv)
              (fun θ => ChartStart E V b (x θ))) :
    ∃ (r : Family ι p ℓ σ) (u : ∀ z, (r z).Letters),
      Nonempty (∀ z, (r z).Issued k D H c t M m n₀ jets) ∧
      (∀ z, (r z).S.C.holes.card ≤ h) ∧ (∀ z, depth ≤ (r z).C) ∧
      ∃ (shift : ∀ b (K : Region), R b K.len → GL (ι b) ℤ_[2]) (paid : Marks ι R),
        (∀ θ b K q, let x := paid θ b K q
          x.Regular ∧ x.B.L < N) ∧
        (∀ θ b K q, dist (recenter (direct θ b K q) W K)
          (recenter (paid θ b K q) W K) ≤ 4 * Real.exp (-k/4)) ∧
        ∀ z (wet : (r z).Wet),
          let x := selected p (fun θ b K q => placed (shift b K q) (paid θ b K q)) z
          (u z).TourAt wet k temp.width D₁ L det N
            (fun θ => inBand (band ι p z) (x θ))
            (fun θ => (labels (x θ) (p.bin z).r).toEquiv)
            (fun θ => ChartStart E V z.1 (x θ)) := by
  have transport (b) (g : Bin R b) (occ : Occupied p b g) :
      ∃ (w : Wire (issuedBand ι b g.r) ℓ σ) (u : w.Letters),
        Nonempty (w.Issued k D H c t M m n₀ jets) ∧ w.S.C.holes.card ≤ h ∧ depth ≤ w.C ∧
        ∃ (d : GL (ι b) ℤ_[2]) (y : Spin → Smooth (ι b)),
          (∀ θ, (y θ).Regular ∧ (y θ).B.L < N) ∧
          (∀ θ, dist (recenter (direct θ b g.r g.g) W g.r)
            (recenter (y θ) W g.r) ≤ 4 * Real.exp (-k/4)) ∧
          ∀ wet, let x := placed d ∘ y
            u.TourAt wet k temp.width D₁ L det N
              (fun θ => inBand (issuedBand ι b g.r) (x θ))
              (fun θ => (labels (x θ) g.r).toEquiv) (fun θ => ChartStart E V b (x θ)) := by
    obtain ⟨w, u, ⟨hw⟩, hh, hd, d, y, reg, price, tours⟩ := use b g occ
    obtain ⟨w', u', hw', hh', eq, walk⟩ :=
      ordinary_band (issuedBand ι b g.r) (temp := temp) (ChartStart E V b) w u hw hh d y tours
    exact ⟨w', u', hw', hh', eq.symm ▸ hd, d, y, reg, price, walk⟩
  choose w u issued holes jets use' using transport
  exact ⟨issuedFamily p w, fun z => u z.1 (p.bin z) ⟨z.2, rfl⟩,
    ⟨fun z => (issued z.1 (p.bin z) ⟨z.2, rfl⟩).some⟩,
    fun z => holes z.1 (p.bin z) ⟨z.2, rfl⟩, fun z => jets z.1 (p.bin z) ⟨z.2, rfl⟩,
    pay_tours p W N direct E V w u regular use'⟩

end Page

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
