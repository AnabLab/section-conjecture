import SectionConjecture.LogBound.LeafLinks.FlagSystem

/-!
# Hall representatives of the reference leaves

Proof-TemplateProducts §§2 and 4. The moving tree leaves the
reference inputs free. Choose them in the original hall so that
their cells are the prescribed template products, in the supplied
digit coordinates of the physical register.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ArchProducts

variable [OperatorBounds] {ι : Type} {b : ChargeScale ι} {s : ι → Side}
    {p : ∀ i, ThermalPrice.Thermal (b.t i)} {X : Safe b.arch}

/-- Each permuted reference template product lifts to the unpadded
hall, using exactly the same widths and permutation. -/
theorem exists_reference (L : FlagTests.FlagTemplateLaws (.arch b s p))
    (G : GHZ.System (b.env s p)) (hs : b.step = b.eps)
    {g : ℕ} (D : Fin g → ThermalReg b.climate) (hD : ∀ j, (D j).Warm)
    (π : ∀ i, X.post i ≃ ∀ j, D j i) (u : Fin g → ℝ) (hu : ∀ j, 0 ≤ u j) :
    ∃ x : Hall (.arch b s p) X,
      x.toCell = run (MatrixIso.perm (X := row D) (Y := X.post) fun i => (π i).symm)
        (templates G D u) := by
  let A := fun j => (D j).toReg.safe b.arch
  refine ⟨run (AdmissibleGate.perm (X := TapTemplates.row A) (Y := X) fun i => (π i).symm)
    (ValuedProducts.templates (.arch b s p) A u), ?_⟩
  rw [Zone.toCell_run, toCell_templates L G hs A u (fun j => warm_safe hs (hD j))
    (fun j => (hD j).dyadic) hu]

end
end SectionConjecture.LogBound.LeafLinks
