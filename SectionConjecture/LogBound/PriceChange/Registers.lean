import SectionConjecture.LogBound.PriceChange.Templates
import SectionConjecture.LogBound.LeafLinks.Register

/-!
# The two digit registers under the price change

Trmean 53–58 and Proof-TemplateProducts §§2, 4. Both gates remain on
the original board, while the profile is used only for the placement estimate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open LeafTemplates ArchProducts LeafLinks
open scoped Classical

variable {ι : Type} {b : ChargeScale ι} {s : ι → Side}
    {p p' : ∀ i, ThermalPrice.Thermal (b.t i)} {X : Safe b.arch}
    [OperatorBounds] (L : FlagTests.FlagTemplateLaws (.arch b s p))
    (L' : FlagTests.FlagTemplateLaws (.arch b s p'))
    (T : GHZ.System (b.env s p')) (hs : b.step = b.eps)
    (he : ∀ᶠ i in b.U, p i = p' i)

local notation "send" => PriceChange.cell (W := b.env s p) (p' := p') he

include L L' hs in
/-- Realize the very same padded digit list without changing the moving leaf. -/
theorem moving_register {x : Hall (.arch b s p) X} {u : List ℝ} (hx : X.post.Warm)
    (hu : ∀ t ∈ u, 0 ≤ t) (h : Displays x u) :
    ∃ (A : Fin (u.length + 1) → ThermalReg b.climate)
      (_cf : ∀ j i, GHZ.Config (A j i)) (φ : ∀ i, X.post i ≃ ∀ j, A j i),
      (∀ j, (A j).Warm) ∧
        send x.toCell = run (MatrixIso.perm (X := row A) (Y := X.post) fun i => (φ i).symm)
          (templates T A (Fin.cons 0 u.get)) := by
  obtain ⟨D, B, hw, π, rfl⟩ := h
  obtain ⟨hd, hB⟩ := dyadic_factors (X := X.toReg) hx.dyadic (fun j => (D j).toReg) B.toReg π
  let y : Hall (.arch b s p') X :=
    run (AdmissibleGate.perm π)
      (ValuedProducts.templates (.arch b s p') D u.get ⊠ hallO (.arch b s p') B)
  obtain ⟨A, c, φ, hA, hφ⟩ := LeafLinks.realize L' T hs hx hu
    (show Displays y u from ⟨D, B, hw, π, rfl⟩)
  refine ⟨A, c, φ, hA, ?_⟩
  have hu' : ∀ j, 0 ≤ u.get j := fun j => hu _ (List.get_mem ..)
  rw [← hφ]
  unfold y
  rw [Zone.toCell_run, Zone.toCell_pack, Zone.toCell_hallO, cell_run, cell_pack, cell_origin,
    cell_templates L T hs he D u.get hw hd hu', Zone.toCell_run, Zone.toCell_pack,
    Zone.toCell_hallO, LeafLinks.toCell_templates L' T hs D u.get hw hd hu']
  rfl

include L hs in
/-- Lift any reference product at the supported prices to a point of the
original hall. The coordinates, temperatures and register are unchanged. -/
theorem reference_register {g : ℕ} (D : Fin g → ThermalReg b.climate)
    (hD : ∀ j, (D j).Warm) (π : ∀ i, X.post i ≃ ∀ j, D j i)
    (u : Fin g → ℝ) (hu : ∀ j, 0 ≤ u j) :
    ∃ x : Hall (.arch b s p) X,
      send x.toCell = run (MatrixIso.perm (X := row D) (Y := X.post) fun i => (π i).symm)
        (templates T D u) := by
  let A := fun j => (D j).toReg.safe b.arch
  refine ⟨run (AdmissibleGate.perm (X := TapTemplates.row A) (Y := X) fun i => (π i).symm)
    (ValuedProducts.templates (.arch b s p) A u), ?_⟩
  rw [Zone.toCell_run, cell_run, cell_templates L T hs he A u (fun j => warm_safe hs (hD j))
    (fun j => (hD j).dyadic) hu]

end
end SectionConjecture.LogBound.PriceChange
