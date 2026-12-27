import SectionConjecture.LogBound.LeafLinks.Config
import SectionConjecture.LogBound.LeafLinks.FlagSystem
import SectionConjecture.LogBound.LeafTemplates.Display

/-!
# The full template register of a moving leaf

Trmean.tex 53–58, Proof-TemplateProducts §§2, 4. The unused
origin depends on the leaf. Keep it inside the register on
which the sampled operator acts.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open LeafTemplates ArchProducts
open scoped Classical

variable {ι : Type} {b : ChargeScale ι} {s : ι → Side}
    {p : ∀ i, ThermalPrice.Thermal (b.t i)} {X : Safe b.arch}
    [OperatorBounds] (L : FlagTests.FlagTemplateLaws (.arch b s p))
    (T : GHZ.System (b.env s p)) (hs : b.step = b.eps)

include L hs in
/-- A product of the specified widths, with all unused factors
accounted for by a single digit of width zero. Every digit has
the thermal bound and a binary encoding for the preparations. -/
theorem realize {x : Hall (.arch b s p) X} {u : List ℝ} (hx : X.post.Warm)
    (hu : ∀ t ∈ u, 0 ≤ t) (h : Displays x u) :
    ∃ (A : Fin (u.length + 1) → ThermalReg b.climate)
      (_cf : ∀ j i, GHZ.Config (A j i)) (φ : ∀ i, X.post i ≃ ∀ j, A j i),
      (∀ j, (A j).Warm) ∧
        x.toCell = run (MatrixIso.perm (X := row A) (Y := X.post) fun i => (φ i).symm)
          (templates T A (Fin.cons 0 u.get)) := by
  obtain ⟨D, B, hw, π, rfl⟩ := h
  obtain ⟨hd, hB⟩ := dyadic_factors (X := X.toReg) hx.dyadic (fun j => (D j).toReg) B.toReg π
  have hwB : B.Warm := (warm_safe (b := b) hs hx).of_dvd fun i => by
    rw [← Fintype.card_congr (π i)]
    change _ ∣ Fintype.card ((TapTemplates.row D) i × B i)
    rw [Fintype.card_prod]
    exact dvd_mul_left _ _
  let A : Fin (u.length + 1) → ThermalReg b.climate := Fin.cons B.post (fun j => (D j).post)
  have hA (j : Fin (u.length + 1)) : (A j).Warm := by
    cases j using Fin.cases with
    | zero => exact warm_post hs hwB hB
    | succ j => exact warm_post hs (hw j) (hd j)
  obtain ⟨φ, hφ⟩ := toCell_spare (X := X) L T hs D B u.get hw hd
    (fun j => hu _ (List.get_mem ..)) π
  exact ⟨A, fun j i => Classical.choice ((hA j).dyadic.nonempty_config i), φ, hA, hφ⟩

end
end SectionConjecture.LogBound.LeafLinks
