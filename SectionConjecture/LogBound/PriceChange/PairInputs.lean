import SectionConjecture.LogBound.PriceChange.PairDesign
import SectionConjecture.LogBound.PriceChange.Registers

/-!
# One chart at each paired input and each reference leaf

Trmean 53–88. The old trays remain passive, and the temperature
and depth are fixed for the entire design.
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
    (G : GHZ.System (b.env s p')) (hs : b.step = b.eps)
    (he : ∀ᶠ i in b.U, p i = p' i)

local notation "send" => PriceChange.cell (W := b.env s p) (p' := p') he


open HodgeBounds LeafPlacement

variable {R : Type} {k t C ζ : ℝ} {m m' : Menu} {r : R → List ℝ}
    (h : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)

local notation "B₀" => pairDesign h F q hc K hz

include L L' hs in
/-- Choose all the charts of a paired design at once. In particular
the reference digits describe the given physical reference leaves
on the joint register, with the same leading origin convention. -/
theorem pair_inputs (hx : X.post.Warm)
    (x : Slot (layout m) × Slot (layout m') → Hall (.arch b s p) X)
    (y : R → Hall (.arch b s p) X)
    (h₁ : ∀ l, Displays (x l) (pairSites k m m' l)) (h₂ : ∀ j, Displays (y j) (r j)) :
    ∃ (D : ∀ l, Fin ((B₀).g l) → ThermalReg b.climate)
      (_cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, X.post i ≃ ∀ j, D l j i),
      (∀ l j, (D l j).Warm) ∧
      ∀ l, send (Sum.elim (fun i => (x i).toCell) (fun j => (y j).toCell) l) =
        run (MatrixIso.perm (X := row (D l)) (Y := X.post) fun i => (π l i).symm)
          (templates G (D l) fun j => ((B₀).θ l j : ℝ) * t) := by
  let u := Sum.elim (pairSites k m m') r
  have hu (l) : ∀ z ∈ u l, 0 ≤ z := by
    intro z hz
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hz
    exact (h.2 l j).1
  have hd (l) : Displays (Sum.elim x y l) (u l) := by
    cases l with
    | inl i => exact h₁ i
    | inr j => exact h₂ j
  choose D cf π hw hd' using fun l => moving_register L L' G hs he hx (hu l) (hd l)
  refine ⟨D, cf, π, hw, fun l => ?_⟩
  have hi := hd' l
  rw [← funext (pairDesign_raw h F q hc K hz l)] at hi
  cases l <;> exact hi

end
end SectionConjecture.LogBound.PriceChange
