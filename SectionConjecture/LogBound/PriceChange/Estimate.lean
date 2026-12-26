import SectionConjecture.LogBound.PriceChange.AtInfinity
import SectionConjecture.LogBound.GatedTrees.Arch
import SectionConjecture.LogBound.FullRows.EvaluatedPerm

/-!
# Pointwise error of the marked complex instruction

Lemma 22.1, trmean 53–88 and Proof-TemplateProducts §§4–6. Read the
compiled term on the original array and compare it to its tree on the
same copied letters. The placement comparison uses the supported
prices only through the common product and the images of the leaves.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence.Schanuel
open Presentation Circuit Window
open ArchDecay (Within)
open ArchProducts

variable {ι : Type} {W : Env ι} {p' : ∀ i, ThermalPrice.Thermal (W.t i)}
    (he : ∀ᶠ i in W.U, W.price i = p' i) [Sound] [HasCellAction] [HasInterchange]
    {X : ThermalReg W.thermalScale} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]

open scoped Matrix.Norms.L2Operator Kronecker

omit [Sound] [HasCellAction] [HasInterchange] in
/-- Padding a belt gate by the identity preserves both norm bounds.
The associators merely reindex the Kronecker product. -/
theorem padded_within {Y Z : ThermalReg W.thermalScale} {a : ℝ}
    {g : Y ◇ X ⇝ Y ◇ X} (hg : Within g a) :
    Within (invG assocG ⨟ (g ⨷ (idG : Z ⇝ Z)) ⨟ assocG) a := by
  have key (i : ι) (M : Matrix (Y i × X i) (Y i × X i) ℂ) :
      let e := Equiv.prodAssoc (Y i) (X i) (Z i)
      ‖e.pmat ℂ * (M ⊗ₖ (1 : Matrix (Z i) (Z i) ℂ)) * e.symm.pmat ℂ‖ ≤ ‖M‖ := by
    intro e
    rw [← Equiv.reindex_pmat, Matrix.l2_opNorm_reindex]
    exact (Matrix.l2_opNorm_kronecker_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg M) Matrix.l2_opNorm_one_le)
  constructor
  · intro ε hε
    filter_upwards [hg.1 ε hε] with i hi
    exact (key i (g.mat i)).trans hi
  · intro ε hε
    filter_upwards [hg.2 ε hε] with i hi
    let e := Equiv.prodAssoc (Y i) (X i) (Z i)
    change ‖e.pmat ℂ * (g.back i ⊗ₖ (1 : Matrix (Z i) (Z i) ℂ) * e.symm.pmat ℂ)‖ ≤ _
    rw [← Matrix.mul_assoc]
    exact (key i (g.back i)).trans hi

omit [Sound] [HasCellAction] [HasInterchange] in
/-- The original leaf bounds suffice for every occupied shear copy
and for the separate identity letter. -/
theorem copies_within (B : OperandLetters.Design)
    {D : ∀ ℓ, Fin (B.g ℓ) → ThermalReg W.thermalScale}
    (c : ∀ ℓ j i, GHZ.Config (D ℓ j i)) (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i)
    (U : B.I ⊕ B.J → (beltP P m ◇ X ⇝ beltP P m ◇ X))
    {a : ℝ} (ha : 0 ≤ a) (hu : ∀ ℓ, Within (U ℓ) a) :
    ∀ i, Within (B.copies idG (templatesGate U (fun ℓ => shearGate (φ ℓ) (c ℓ)) B.q) i) a := by
  apply B.copies_all _ _ (P := fun g => Within g a)
  · apply ArchDecay.Within.of_norm_le <;> apply Eventually.of_forall <;> intro i <;>
      exact Matrix.l2_opNorm_one_le.trans (Real.one_le_exp (div_nonneg ha (W.t_pos i).le))
  · intro ℓ r
    rw [templatesGate_shear]
    exact (padded_within (Z := ampR X B.q) (hu ℓ)).mul_perm _

/-- The clipping and placement errors on either side of the issued
pair. The clipping atom is the identity even on the moving side. -/
theorem arch_error (G : GHZ.System (modify W p')) (hx : X.Warm) (B : OperandLetters.Design)
    (D : ∀ ℓ, Fin (B.g ℓ) → ThermalReg W.thermalScale) (hD : ∀ ℓ j, (D ℓ j).Warm)
    (c : ∀ ℓ j i, GHZ.Config (D ℓ j i)) (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i)
    {τ R : ℝ} (hτ : 0 ≤ τ) (hR : 0 < R) (ht : X.rate * τ ^ 2 ≤ (R * B.C) ^ 2)
    (U : B.I ⊕ B.J → (beltP P m ◇ X ⇝ beltP P m ◇ X))
    (hv : ∀ i, Within
      (B.copies idG (templatesGate U (fun ℓ => shearGate (φ ℓ) (c ℓ)) B.q) i) (R * B.K))
    (y : B.I ⊕ B.J → Cell W X)
    (hy : ∀ ℓ, cell he (y ℓ) =
      run (MatrixIso.perm (X := row (D ℓ)) (Y := X) fun i => (φ ℓ i).symm)
        (templates G (D ℓ) fun j => (B.θ ℓ j : ℝ) * τ)) (e : Bool) :
    let V := templatesGate U (fun ℓ => shearGate (φ ℓ) (c ℓ)) B.q
    let A := GatedTrees.archCode (G := pullProduct he (both G hx 0 τ B.q)) B.pair hR
      (B.copies idG V) (B.copies_o idG V)
    dist ((B.pair.term R e).read (fun i => (A.V i).enter A.g))
      ((B.E e).value fun ℓ => (invG assocG ⨟ (U ℓ ⨷ idG) ⨟ assocG).enter
        (cellO W (beltP P m) ⊠ (y ℓ ⊠ amp (cellO W X) B.q))) ≤
      R * B.ζ + √(X.rate * τ ^ 2 / 2 ^ B.q) := by
  intro V A
  have hG := pull_both_rate he G hx (mul_pos hR B.positive) ht B.q
  have h₁ := GatedTrees.arch_error B.pair hR hG (B.copies idG V) (B.copies_o idG V) hv e
  have h₂ := at_infinity he G hx B D hD c φ hτ U V (fun _ _ => rfl) y hy e
  exact (dist_triangle _ ((B.pair.tree e).value fun i => (A.V i).enter A.g) _).trans
    (add_le_add h₁ h₂)

omit [Sound] [HasCellAction] [HasInterchange] in
/-- A common error budget in signal units suffices at every chart
satisfying the same rate bound. -/
theorem estimate_le (B : OperandLetters.Design) {τ R β : ℝ} (hR : 0 < R)
    (ht : X.rate * τ ^ 2 ≤ (R * B.C) ^ 2) (hβ : B.ζ + B.C / √(2 ^ B.q) ≤ β) :
    R * B.ζ + √(X.rate * τ ^ 2 / 2 ^ B.q) ≤ β * R := by
  have hd : (0 : ℝ) < 2 ^ B.q := by positivity
  calc
    _ ≤ R * B.ζ + √((R * B.C) ^ 2 / 2 ^ B.q) :=
      add_le_add le_rfl (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht hd.le))
    _ = (B.ζ + B.C / √(2 ^ B.q)) * R := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_pos hR B.positive).le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hβ hR.le

end
end SectionConjecture.LogBound.PriceChange
