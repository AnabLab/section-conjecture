import SectionConjecture.LogBound.LeafLinks.Translate
import SectionConjecture.LogBound.LeafLinks.Private
import SectionConjecture.LogBound.OperandSheets.Stored
import SectionConjecture.LogBound.PriceChange.Atoms

/-!
# The raw bank of the sampled leaves

Trsync 35–49, trwindow 209–221 and trmean 53–76. Read the selected roots
at their assigned slots, using the actual embedding for this bank. Store
the array on the bank's ports and put the shears in the same numbering.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Schanuel Presentation Circuit ShiftedLattice Window
open FullRows PlacementMean ArchProducts OperandLetters OperandSheets
open scoped Classical

section Phases

open BoundaryCosts JointPlan

variable {o o' m m' d n : ℕ} {J J' : Type}
    (a : RowLaws.Angles o d m) (e : Fin m ≃ J) (f : Bool → J)
    (p : Bool → Fin d) (v : Roots d n) (j : Fin n) (θ : Circle)

local notation "phase₀" => privatePhases a e f p v j θ

/-- A raw page may have a different list of variables. Only the selected
starting and cusp slots, powers and shifts must be those of the marking. -/
theorem page_angles (a' : RowLaws.Angles o' d m') (e' : Fin m' ≃ J') (ψ : Bool ↪ J')
    (hs : ∀ b, a'.slot (e'.symm (ψ b)) = finSumFinEquiv (.inr (p b)))
    (hw : ∀ b, a'.wind (e'.symm (ψ b)) = a.wind (e.symm (f b)))
    (ht : ∀ b, a'.shift (e'.symm (ψ b)) = a.shift (e.symm (f b)))
    (x : UnitAddTorus (Fin o')) (z : UnitAddTorus (Fin d)) (i : ℕ) :
    angles (phase₀).u (phase₀).j (z, (phase₀).α z * (phase₀).τ i) =
      a'.tint e' (x, z) ∘ ψ := by
  rw [← private_tint a' e' ψ p v j θ hs x z i]
  simp only [angles, privatePhases, privateRoot, Roots.read, hw, ht]
  rfl

end Phases

section Bank

variable {α I J F K : Type} [Fintype I] [Fintype J] [Field F] [Field K] [NumberField K]
    {W : Env α} {X : ThermalReg W.thermalScale}
    {P : ℕ} [NeZero P] {m : α → ℕ} [∀ i, NeZero (m i)]
    (D : Design) (A : ∀ l, Fin (D.g l) → ThermalReg W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (A l j i)) (π : ∀ l i, X i ≃ ∀ j, A l j i)
    (M : α → PortLayout)
    (rel : ∀ i, (beltP P m ◇ (X ◇ ampR X D.q)) i ≃ (M i).port)
    (φ : α → F →+* qbar) (ι : α → K →+* qbar) (ψ : α → I ↪ J)
    (g : ∀ i, D.I → Air I F (M i).port)

/-- The original full-array units of the chart, descended onto the
issued bank, with the shears transported by the same port equivalence. -/
def loadedPlacement (i : α) : Placement D (M i) J K :=
  placedUnits (ι i) (rel i) (fun l r => templatesPorts π cf D.q (l, some r) i)
    (fun l => renameGate (ψ i) (upU (φ i) (g i l)))

variable (σ : α → qbar →+* ℂ) (e : α → J → ℕ+) (S : α → J → ℝ) (θ : α → J → Circle)
    (σ₀ : F →+* ℂ) (e₀ : I → ℕ+) (S₀ : I → ℝ) (θ₀ : α → I → Circle)
    (s : ∀ i, GrowthBudget K (e i))
    (U : D.I ⊕ D.J → (beltP P m ◇ X ⇝ beltP P m ◇ X))

local notation "bank" => loadedPlacement D A cf π M rel φ ι ψ g
local notation "src" => (fun i => Sum.elim (g i) (fun _ : D.J => 1))
local notation "raw" => (fun i => Port.tinted (RingHom.comp (σ i) (ι i)) (e i) (S i) (θ i))
local notation "base" => (fun i => Port.tinted σ₀ e₀ S₀ (θ₀ i))
local notation "act₀" => (fun l => (invG assocG ⨟ (U l ⨷ idG) ⨟ assocG :
  beltP P m ◇ (X ◇ ampR X D.q) ⇝ _))
local notation "V" => templatesGate U (fun l => shearGate (π l) (cf l)) D.q

set_option maxHeartbeats 400000 in
/-- Transfer the chart comparison to the moving and reference leaves
at the issued prices and evaluate every letter of the design. -/
theorem loaded_readings
    (hσ : ∀ᶠ i in W.U, σ₀ = (σ i).comp (φ i))
    (hr : ∀ᶠ i in W.U, ∀ b, S₀ b / (e₀ b : ℕ) = S i (ψ i b) / (e i (ψ i b) : ℕ))
    (ht : ∀ᶠ i in W.U, θ₀ i = θ i ∘ ψ i)
    (hs : ∀ l, ∀ᶠ i in W.U, Stored (ι i) (s i) (renameGate (ψ i) (upU (φ i) (g i l))))
    (ha : ∀ l, ∀ᶠ i in W.U, (base i).Absolute (src i l).val ∧ (base i).Absolute (src i l).inv)
    (he : ∀ l, ∀ᶠ i in W.U, (act₀ l).mat i =
      ((base i).evalM (src i l).val).submatrix (rel i) (rel i)) :
    (∀ l, ∀ᶠ i in W.U, (act₀ l).mat i =
      ((raw i).evalM ((bank i).leaf l).val).submatrix (rel i) (rel i)) ∧
    (∀ b, ∀ᶠ i in W.U, (D.copies idG (V) b).mat i =
      ((raw i).evalM ((bank i).gates b).val).submatrix (rel i) (rel i)) := by
  have hq : ∀ᶠ i in W.U, base i = ⟨(σ i).comp (φ i), (raw i).z ∘ ψ i⟩ := by
    filter_upwards [hσ, hr, ht] with i hσi hri hti
    rw [hσi, hti]
    refine congrArg (Port.mk (f := .arch) ((σ i).comp (φ i))) ?_
    funext b
    simp only [Port.tinted, Puiseux.tint, Puiseux.rad, Function.comp_apply, hri]
  obtain ⟨ha', he'⟩ := translated_leaves φ ι ψ σ raw base g (fun i => (bank i).motion)
    (R := D.J) (fun l i => (act₀ l).mat i) rel (.of_forall fun _ => rfl) hq
    (fun l => (hs l).mono fun _ hi => hi.upU_downU) ha he
  exact ⟨he', PriceChange.copies_eval D A cf π U M bank raw rel ha' he'
    (fun _ _ => .of_forall fun _ => rfl)⟩

end Bank

end
end SectionConjecture.LogBound.LeafLinks
