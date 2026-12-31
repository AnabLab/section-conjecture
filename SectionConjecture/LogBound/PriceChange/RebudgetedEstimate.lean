import SectionConjecture.LogBound.PriceChange.Estimate

/-!
# The complex gate estimate with a shared compilation budget

For trmean, Lemma `lem:compile5`, lines 53–58 and 67–106, and
Proof-TemplateProducts §§5–6. Keep the actual copied gates and
the pulled-back wire product when changing the cutoff and mesh.
Equality of the raw trees transfers the placement estimate; the
clipping estimate uses the new pair's own valid budget.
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

/-- Compiling the same raw trees with another valid budget preserves
the sum of the clipping and placement errors at the actual complex
leaf inputs. The conclusion covers either operand of the new code. -/
theorem rebudgeted_arch_error
    (G : GHZ.System (modify W p')) (hx : X.Warm) (B : OperandLetters.Design)
    (T : GatedTrees.Pair B.α B.positive B.K B.ζ) (ho : T.o = .base)
    (trees : ∀ e, T.tree e = B.pair.tree e)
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
    let A := GatedTrees.archCode (G := pullProduct he (both G hx 0 τ B.q)) T hR
      (B.copies idG V) (by rw [ho]; rfl)
    dist ((T.term R e).read (fun i => (A.V i).enter A.g))
      ((B.E e).value fun ℓ => (invG assocG ⨟ (U ℓ ⨷ idG) ⨟ assocG).enter
        (cellO W (beltP P m) ⊠ (y ℓ ⊠ amp (cellO W X) B.q))) ≤
      R * B.ζ + √(X.rate * τ ^ 2 / 2 ^ B.q) := by
  intro V A
  have hG := pull_both_rate he G hx (mul_pos hR B.positive) ht B.q
  have h₁ := GatedTrees.arch_error T hR hG (B.copies idG V) (by rw [ho]; rfl) hv e
  have h₂ := at_infinity he G hx B D hD c φ hτ U V (fun _ _ => rfl) y hy e
  rw [← trees e] at h₂
  exact (dist_triangle _ ((T.tree e).value fun i => (A.V i).enter A.g) _).trans
    (add_le_add h₁ h₂)

end
end SectionConjecture.LogBound.PriceChange
