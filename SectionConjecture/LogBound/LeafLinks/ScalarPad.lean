import SectionConjecture.LogBound.FullRows.Combine
import SectionConjecture.LogBound.PriceChange.Scalar

/-!
# Leaving the transport modes idle in the scalar leaf

Trwindow 135–161 and 209–221. The active scalar page has the transport
modes on the left. Give the two registers their own numberings and read
the scalar gate in the right register without spending any more budget.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit VolumeComparison Puiseux Groups
open FullRows LeafGates

section Pad

variable {L G : Type} [Fintype L] [Field G]

/-- After lifting the scalar coefficients, the budget of the original
unit suffices for the scalar input of `jointPump_stored`. -/
theorem scalarPad_stored (M : Type) [Fintype M] [DecidableEq M]
    {Y K : Type} [Fintype Y] [DecidableEq Y] [Field K] [NumberField K]
    {χ : G →+* qbar} {ι : K →+* qbar} {d : L → ℕ+} {s : GrowthBudget K d}
    {h : Air L G Y} (hh : Stored ι s (upU χ h)) :
    Stored ι s (upU χ (glTens ((1 : Air L G M), h))) := by
  rw [upU_glTens, map_one]
  exact hh.one_kron

variable {α R : Type} {W : Env α} {M Y : ThermalReg W.thermalScale}
    {M' Y' : α → Type} [∀ i, Fintype (M' i)] [∀ i, DecidableEq (M' i)]
    [∀ i, Fintype (Y' i)] [∀ i, DecidableEq (Y' i)]
    (ρ : ∀ i, M i ≃ M' i) (t : ∀ i, Y i ≃ Y' i) (p : α → Port L G .arch)
    (h : ∀ i, R → Air L G (Y' i)) (N : R → Y ⇝ Y)

local notation "raw" => (fun i l => glTens ((1 : Air L G (M' i)), h i l))
local notation "order₀" => (fun i => Equiv.prodCongr (ρ i) (t i))

/-- The two scalar hypotheses of `paired_copies_eval` with a fresh
register on the left. Both row numberings may vary with the page. -/
theorem scalarPad_readings
    (hh : ∀ l, ∀ᶠ i in W.U, (p i).Absolute (h i l).val ∧ (p i).Absolute (h i l).inv)
    (hn : ∀ l, ∀ᶠ i in W.U, (N l).mat i =
      ((p i).evalM (h i l).val).submatrix (t i) (t i)) :
    (∀ l, ∀ᶠ i in W.U, (p i).Absolute (raw i l).val ∧ (p i).Absolute (raw i l).inv) ∧
    (∀ l, ∀ᶠ i in W.U, (idG ⨷ N l : M ◇ Y ⇝ _).mat i =
      ((p i).evalM (raw i l).val).submatrix (order₀ i) (order₀ i)) := by
  have read (l : R) : ∀ᶠ i in W.U, Reads (p i) (h i l)
      ((p i).evalM (h i l).val) ((p i).evalM (h i l).inv) :=
    (hh l).mono fun _ hi => ⟨hi.1, hi.2, rfl, rfl⟩
  constructor
  · intro l
    filter_upwards [read l] with i hi
    have hp := (Reads.one (X := M' i)).tensor hi
    exact ⟨hp.abs, hp.abs_inv⟩
  · intro l
    filter_upwards [read l, hn l] with i hi he
    have hp := (Reads.one (X := M' i)).tensor hi
    rw [hp.mat]
    simp only [he]
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

end Pad

section Actual

open HodgeBounds HodgeBounds.FourierGates PriceChange
open scoped Alphabet

variable [Digit] [OperatorBounds] {α R : Type} {P : SeedTable} {X : Type}
    [PeriodBounds.Alphabet X] {q : Pile} {G : Type} [Field G] {K : ArithmeticPlans α}
    {F : Pod α} {ℓ : PrescribedBranch G} {σ : G →+* ℂ}
    {g : K.GateEvaluation P (Fleet Bool G)} (hr : Rates K F ℓ σ g)
    (θ : Spin) (x : R → SeedLeaf P X q) {M : ThermalReg F.W.thermalScale}
    {M' : α → Type} [∀ i, Fintype (M' i)] [∀ i, DecidableEq (M' i)]
    (ρ : ∀ i, M i ≃ M' i)

local notation "source" => (fun i l => collect K i (fun j => g j i) (x l))
local notation "raw" => (fun i l => glTens ((1 : Air Bool G (M' i)), source i l))
local notation "order₀" => (fun i => Equiv.prodCongr (ρ i) (Equiv.refl (K.table X q i)))

/-- The scalar rows collected at one private angle, including any
repetitions of the same leaf in the paired design. -/
theorem scalarGate_pad_readings :
    (∀ l, ∀ᶠ i in F.b.U, (ℓ.port σ θ).Absolute (raw i l).val ∧
      (ℓ.port σ θ).Absolute (raw i l).inv) ∧
    (∀ l, ∀ᶠ i in F.b.U, (idG ⨷ scalarGate hr θ (x l) :
        M ◇ ((K.table X q).safe F.C.mood).post ⇝ _).mat i =
      ((ℓ.port σ θ).evalM (raw i l).val).submatrix (order₀ i) (order₀ i)) := by
  refine scalarPad_readings (W := F.W) (M := M) (Y := ((K.table X q).safe F.C.mood).post)
    (Y' := fun i => K.table X q i)
    ρ (fun i => Equiv.refl _) (fun _ => ℓ.port σ θ) source
    (fun l => scalarGate hr θ (x l)) ?_ ?_
  · exact fun l => (scalarGate_reads hr (x l)).mono fun _ hi =>
      ⟨(hi θ).abs, (hi θ).abs_inv⟩
  · exact fun l => (scalarGate_reads hr (x l)).mono fun _ hi => (hi θ).mat.symm

end Actual

end
end SectionConjecture.LogBound.LeafLinks
