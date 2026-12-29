import SectionConjecture.LogBound.SeedEstimates.IssuedBand

/-!
# Use the arithmetic rows at the occupied bins

Trmark 155–220 and trcal 114–189. The whole family of wires and
letters is determined by the arithmetic issue before any choice of
displaced flags or rotations. Choose one payment per occupied bin
and carry it through all slots of this family.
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
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (w : ∀ b (g : Bin R b), Occupied p b g → Wire ⟨Groups.FI.of (ι b), g.r⟩ ℓ σ)
    (u : ∀ b g h, (w b g h).Letters)
    {k : ℝ} {temp : Therm}
    {D H c t M D₁ : ℝ} {m n₀ jets h L det N : ℕ}

/-- No choice is made at a repeated visit. -/
def rowFamily : Family ι p ℓ σ :=
  issuedFamily p fun b g h => (wireOnBand (issuedBand ι b g.r) (w b g h) (u b g h)).1

def rowLetters (z : B × Fin n) : (rowFamily p w u z).Letters :=
  (wireOnBand (band ι p z) (w z.1 (p.bin z) ⟨z.2, rfl⟩) (u z.1 (p.bin z) ⟨z.2, rfl⟩)).2

theorem rowFamily.issued {depth : ℕ}
    (issue : ∀ b g h, (w b g h).Issued k D H c t M m n₀ jets)
    (holes : ∀ b g occ, (w b g occ).S.C.holes.card ≤ h)
    (deep : ∀ b g occ, depth ≤ (w b g occ).C) :
    let r := rowFamily p w u
    Nonempty (∀ z, (r z).Issued k D H c t M m n₀ jets) ∧
      (∀ z, (r z).S.C.holes.card ≤ h) ∧ (∀ z, depth ≤ (r z).C) := by
  have same (b) (g : Bin R b) (occ : Occupied p b g) := wireOnBand.issued (issuedBand ι b g.r)
    (w b g occ) (u b g occ) (issue b g occ)
  intro r
  exact ⟨⟨fun z => (same z.1 (p.bin z) ⟨z.2, rfl⟩).1.some⟩,
    fun z => (same z.1 (p.bin z) ⟨z.2, rfl⟩).2.1.trans_le (holes z.1 (p.bin z) ⟨z.2, rfl⟩),
    fun z => (deep z.1 (p.bin z) ⟨z.2, rfl⟩).trans_eq (same z.1 (p.bin z) ⟨z.2, rfl⟩).2.2.symm⟩

variable {a : ThermalData k} (W : GridW a temp)
    {Tag : B → Type} {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    (E : ∀ j, ArchChart (β j)) (V : ∀ j, Set (T j))

/-- One motion and a tour for the given letters at each occupied bin. -/
def BinTours (D₁ : ℝ) (L det N : ℕ) (direct : Marks ι R) : Prop :=
  ∀ b g (occ : Occupied p b g), ∃ (d : GL (ι b) ℤ_[2]) (y : Spin → Smooth (ι b)),
      (∀ θ, (y θ).Regular ∧ (y θ).B.L < N) ∧
      (∀ θ, dist (recenter (direct θ b g.r g.g) W g.r)
        (recenter (y θ) W g.r) ≤ 4 * Real.exp (-k/4)) ∧
      ∀ wet, let x := placed d ∘ y
        (u b g occ).TourAt wet k temp.width D₁ L det N x
          (fun θ => (labels (x θ) g.r).toEquiv) (fun θ => ChartStart E V b (x θ))

/-- The tours of the same table read at every slot, in the enumeration
of the measured page. -/
def SlotTours (k width H : ℝ) (L det N : ℕ) (x : Marks ι R) : Prop :=
  ∀ z (wet : (rowFamily p w u z).Wet),
    let y := selected p x z
    (rowLetters p w u z).TourAt wet k width H L det N
      (fun θ => inBand (band ι p z) (y θ))
      (fun θ => (labels (y θ) (p.bin z).r).toEquiv)
      (fun θ => ChartStart E V z.1 (y θ))

/-- One payment for the original letters, used on every occurrence
of its bin. No flag on a vacant bin is required. -/
theorem rowFamily.tours (direct : Marks ι R)
    (use : BinTours p w u W E V D₁ L det N direct) :
    ∃ (d : ∀ b g, Occupied p b g → GL (ι b) ℤ_[2])
      (paid : ∀ b g, Occupied p b g → Spin → Smooth (ι b)),
      (∀ b g occ θ, let x := paid b g occ θ
        x.Regular ∧ x.B.L < N) ∧
      (∀ b (g : Bin R b) occ θ, dist (recenter (direct θ b g.r g.g) W g.r)
        (recenter (paid b g occ θ) W g.r) ≤ 4 * Real.exp (-k/4)) ∧
      ∀ z (wet : (rowFamily p w u z).Wet),
        let g := p.bin z
        let occ : Occupied p z.1 g := ⟨z.2, rfl⟩
        let x := placed (d z.1 g occ) ∘ paid z.1 g occ
        (rowLetters p w u z).TourAt wet k temp.width D₁ L det N
          (fun θ => inBand (band ι p z) (x θ))
          (fun θ => (labels (x θ) g.r).toEquiv)
          (fun θ => ChartStart E V z.1 (x θ)) := by
  unfold BinTours at use
  choose d y regular price walk using use
  refine ⟨d, y, regular, price, fun z => ?_⟩
  let g := p.bin z
  have occ : Occupied p z.1 g := ⟨z.2, rfl⟩
  exact wireOnBand.tours (band ι p z) (temp := temp) (w z.1 g occ) (u z.1 g occ)
    (ChartStart E V z.1) (d z.1 g occ) (y z.1 g occ) (walk z.1 g occ)

end SectionConjecture.LogBound.SeedEstimates.ArchSlice
