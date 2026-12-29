import SectionConjecture.LogBound.LeafLinks.JointPump
import SectionConjecture.LogBound.LeafLinks.ProductGate
import SectionConjecture.LogBound.OperandSheets.Stored
import SectionConjecture.LogBound.PriceChange.Atoms

/-!
# Reading the letters of a paired placement

Trwindow 209–221, trmean 53–76 and Proof-TemplateProducts §§4–6.
Place each moving and scalar pair as a single unit in the bank's field.
The references need only a shear, with the same numbering of ports.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open Filter OAI.Analysis.MatrixNorm OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Schanuel Presentation Circuit ShiftedLattice Window
open HodgeBounds.FourierGates FullRows PlacementMean ArchProducts OperandLetters OperandSheets
open scoped Classical

variable {α I L J F G K : Type} [Fintype I] [Fintype L] [Fintype J]
    [Field F] [Field G] [Field K] [NumberField K]
    {W : Env α} {X Y : ThermalReg W.thermalScale}
    {P : ℕ} [NeZero P] {m : α → ℕ} [∀ i, NeZero (m i)]
    (B : Design) (A : ∀ l, Fin (B.g l) → ThermalReg W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (A l j i)) (π : ∀ l i, (X ◇ Y) i ≃ ∀ j, A l j i)
    (Z : α → PortLayout)
    (rel : ∀ i, (beltP P m ◇ ((X ◇ Y) ◇ ampR (X ◇ Y) B.q)) i ≃ (Z i).port)
    {X' Y' : α → Type} [∀ i, Fintype (X' i)] [∀ i, DecidableEq (X' i)]
    [∀ i, Fintype (Y' i)] [∀ i, DecidableEq (Y' i)]
    (r : ∀ i, X i ≃ X' i) (t : ∀ i, Y i ≃ Y' i) (js jc : I)
    (φ : α → F →+* qbar) (χ : α → G →+* qbar) (ι : α → K →+* qbar)
    (ψ : α → I ↪ J) (ξ : α → L ↪ J)
    (g : ∀ i, B.I → Air I F (X' i)) (h : ∀ i, B.I → Air L G (Y' i))

/-- Descend the joint units to the bank field and install the physical
preparations at the ports of the same bank. -/
def pairedPlacement (i : α) : Placement B (Z i) J K :=
  placedUnits (ι i) (rel i) (fun l a => templatesPorts π cf B.q (l, some a) i)
    (fun l => jointPump (P * m i) (r i) (t i) js jc (rel i)
      (φ i) (χ i) (ψ i) (ξ i) (g i l) (h i l))

variable [DecidableEq I] (σ : α → qbar →+* ℂ)
    (p : α → Port J K .arch) (q : α → Port I F .arch) (q' : α → Port L G .arch)
    {e : α → J → ℕ+} (s : ∀ i, GrowthBudget K (e i))
    (M : B.I → beltP P m ◇ X ⇝ beltP P m ◇ X) (N : B.I → Y ⇝ Y)

local notation "bank" => pairedPlacement B A cf π Z rel r t js jc φ χ ι ψ ξ g h
local notation "belt₀" => (dftGate (fun i => P * m i) ⨷ idG :
  beltP P m ◇ (X ◇ Y) ⇝ beltP P m ◇ (X ◇ Y))
local notation "U" => (Sum.elim (fun l => invG belt₀ ⨟ pairedGate (M l) (N l) ⨟ belt₀)
  (fun _ : B.J => idG))
local notation "V" => templatesGate U (fun l => shearGate (π l) (cf l)) B.q

variable (hj : js ≠ jc)
    (hp : ∀ᶠ i in W.U, (p i).σ = (σ i).comp (ι i))
    (hq : ∀ᶠ i in W.U, q i = ⟨(σ i).comp (φ i), (p i).z ∘ ψ i⟩)
    (hq' : ∀ᶠ i in W.U, q' i = ⟨(σ i).comp (χ i), (p i).z ∘ ξ i⟩)
    (hs : ∀ l, ∀ᶠ i in W.U, Stored (ι i) (s i)
      (jointPump (P * m i) (r i) (t i) js jc (rel i)
        (φ i) (χ i) (ψ i) (ξ i) (g i l) (h i l)))
    (hg : ∀ l, ∀ᶠ i in W.U, (q i).Absolute (g i l).val ∧ (q i).Absolute (g i l).inv)
    (hh : ∀ l, ∀ᶠ i in W.U, (q' i).Absolute (h i l).val ∧ (q' i).Absolute (h i l).inv)
    (hm : ∀ l, ∀ᶠ i in W.U, (M l).mat i = rowBlockDiagonal fun j : Fin (P * m i) =>
      ((samplePort (P * m i) js jc (q i) j).evalM (g i l).val).submatrix (r i) (r i))
    (hn : ∀ l, ∀ᶠ i in W.U, (N l).mat i = ((q' i).evalM (h i l).val).submatrix (t i) (t i))

include hj hp hq hq' hs hg hh hm hn

/-- Read the descended pair or the identity before each preparation.
This gives the leaf equation needed by the issued growth estimate. -/
theorem paired_readings (l : B.I ⊕ B.J) :
    ∀ᶠ i in W.U, (p i).Absolute ((bank i).leaf l).val ∧
      (invG assocG ⨟ (U l ⨷ idG) ⨟ assocG :
        beltP P m ◇ ((X ◇ Y) ◇ ampR (X ◇ Y) B.q) ⇝ _).mat i =
      ((p i).evalM ((bank i).leaf l).val).submatrix (rel i) (rel i) := by
  cases l with
  | inl l =>
    filter_upwards [hp, hq, hq', hs l, hg l, hh l, hm l, hn l] with i a b c d f k u v
    have he := jointPump_eval (W := W) (X := X) (Y := Y) (A := ampR (X ◇ Y) B.q)
      (fun i => P * m i) (M l) (N l) i (r i) (t i) (rel i) hj (φ i) (χ i) (ψ i) (ξ i)
      (g i l) (h i l) (ι i) (σ i) a b c d.upU_downU f k u v
    rw [Sum.elim_inl, paired_conj]
    exact ⟨he.1.1, he.2⟩
  | inr l =>
    refine .of_forall fun i => ⟨Puiseux.absoluteM_one, ?_⟩
    rw [Sum.elim_inr, par_id_id, id_seq, inv_seq_self]
    exact FullRows.evaluated_one (W := W) (P' := fun i => (Z i).port) p rel i

/-- The block readings of the moving rows and the single readings of
the stationary rows evaluate all letters of the paired design, including
the references and the clipping letter. -/
theorem paired_copies_eval :
    ∀ b, ∀ᶠ i in W.U, (B.copies idG (V) b).mat i =
      ((p i).evalM ((bank i).gates b).val).submatrix (rel i) (rel i) := by
  have read := paired_readings B A cf π Z rel r t js jc φ χ ι ψ ξ g h σ p q q' s M N
    hj hp hq hq' hs hg hh hm hn
  exact PriceChange.copies_eval B A cf π U Z bank p rel
    (fun l => (read l).mono fun _ hi => hi.1) (fun l => (read l).mono fun _ hi => hi.2)
    (fun _ _ => .of_forall fun _ => rfl)

end
end SectionConjecture.LogBound.LeafLinks
