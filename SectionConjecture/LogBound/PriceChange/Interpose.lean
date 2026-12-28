import SectionConjecture.LogBound.PriceChange.PairInputs
import SectionConjecture.LogBound.LeafLinks.ScalarOrder

/-!
# Empty scalar modes in the paired digit charts

Trcal 449–478 and trmean 53–88. Insert the transport modes in both
input families before choosing the charts. They join the unused
registers at the origin and preserve both lists of widths.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit
open LeafTemplates ArchProducts
open scoped Classical

namespace LeafLinks

variable [OperatorBounds] {ι : Type}

/-- Insert the origin of the scalar transport modes into a joint point.
This also works for coupled references. -/
def interposeHall {C : PriceSystem ι} {X Y : Safe C.mood}
    (M : Safe C.mood) (x : Hall C (X ◇ Y)) : Hall C (X ◇ M ◇ Y) :=
  run (assocG ⨟ (idG ⨷ swapG)) (x ⊠ hallO C M)

open AdmissibleGate.PermTrace in
/-- The change of order is a permutation. All digits are retained. -/
theorem interposeHall_display {C : PriceSystem ι} {X Y : Safe C.mood}
    (M : Safe C.mood) {x : Hall C (X ◇ Y)} {u : List ℝ} (h : Displays x u) :
    Displays (interposeHall M x) u := by
  refine (h.extra M).move ?_
  simp only [interposeHall, perm_idG, perm_assocG, perm_swapG, perm_par, perm_seq]
  exact ⟨_, rfl⟩

/-- The physical point is the exact input used by the scalar tray order. -/
theorem interposeHall_toCell {b : ChargeScale ι} {s : ι → Side}
    {p : ∀ i, ThermalPrice.Thermal (b.t i)} {X Y : Safe b.arch}
    (M : Safe b.arch) (x : Hall (.arch b s p) (X ◇ Y)) :
    (interposeHall M x).toCell =
      interpose (W := b.env s p) (X := X.post) (Y := Y.post) M.post x.toCell := by
  rw [interposeHall, Zone.toCell_run, Zone.toCell_pack, Zone.toCell_hallO]
  rfl

end LeafLinks

namespace PriceChange

open HodgeBounds LeafPlacement LeafLinks

variable {ι : Type} {b : ChargeScale ι} {s : ι → Side}
    {p p' : ∀ i, ThermalPrice.Thermal (b.t i)} {X Y : Safe b.arch}
    [OperatorBounds] (L : FlagTests.FlagTemplateLaws (.arch b s p))
    (L' : FlagTests.FlagTemplateLaws (.arch b s p'))
    (G : GHZ.System (b.env s p')) (hs : b.step = b.eps)
    (he : ∀ᶠ i in b.U, p i = p' i)
    {R : Type} {k t C ζ : ℝ} {m m' : Menu} {r : R → List ℝ}
    (h : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (M : Safe b.arch) (hx : X.post.Warm) (hm : M.post.Warm) (hy : Y.post.Warm)

local notation "send" => PriceChange.cell (W := b.env s p) (p' := p') he
local notation "B₀" => pairDesign h F q hc K hz
local notation "joint" => X.post ◇ M.post ◇ Y.post
local notation "insert₀" => interpose (W := b.env s p) (X := X.post) (Y := Y.post) M.post

include L L' hs hx hm hy in
/-- Use the paired design unchanged after inserting the modes into
the moving inputs and the reference inputs. -/
theorem interposed_inputs
    (x : Slot (layout m) × Slot (layout m') → Hall (.arch b s p) (X ◇ Y))
    (y : R → Hall (.arch b s p) (X ◇ Y))
    (h₁ : ∀ l, Displays (x l) (pairSites k m m' l)) (h₂ : ∀ j, Displays (y j) (r j)) :
    ∃ (D : ∀ l, Fin ((B₀).g l) → ThermalReg b.climate)
      (_cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, (joint) i ≃ ∀ j, D l j i),
      (∀ l j, (D l j).Warm) ∧
      ∀ l, send (Sum.elim (fun i => (insert₀) (x i).toCell)
        (fun j => (insert₀) (y j).toCell) l) =
        run (MatrixIso.perm (X := row (D l)) (Y := joint) fun i => (π l i).symm)
          (templates G (D l) fun j => ((B₀).θ l j : ℝ) * t) := by
  obtain ⟨D, cf, π, hw, hd⟩ := pair_inputs L L' G hs he h F q hc K hz
    (X := X ◇ M ◇ Y) (hx.pair (hm.pair hy))
    (fun i => interposeHall M (x i)) (fun j => interposeHall M (y j))
    (fun i => interposeHall_display M (h₁ i)) (fun j => interposeHall_display M (h₂ j))
  exact ⟨D, cf, π, hw, by simpa only [interposeHall_toCell] using hd⟩

include L L' hs hx hm hy in
/-- At a pair of preparation slots the new scalar factor is the origin
followed by the fixed scalar leaf. References can remain coupled. -/
theorem interposed_columns
    (x : Slot (layout m) → Hall (.arch b s p) X)
    (a : Slot (layout m') → Hall (.arch b s p) Y)
    (y : R → Hall (.arch b s p) (X ◇ Y))
    (h₁ : ∀ i j, Displays (x i ⊠ a j) (sites k m i ++ sites k m' j))
    (h₂ : ∀ j, Displays (y j) (r j)) :
    ∃ (D : ∀ l, Fin ((B₀).g l) → ThermalReg b.climate)
      (_cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, (joint) i ≃ ∀ j, D l j i),
      (∀ l j, (D l j).Warm) ∧
      ∀ l, send (Sum.elim (fun i => (x i.1).toCell ⊠ cellO (b.env s p) M.post ⊠ (a i.2).toCell)
        (fun j => (insert₀) (y j).toCell) l) =
        run (MatrixIso.perm (X := row (D l)) (Y := joint) fun i => (π l i).symm)
          (templates G (D l) fun j => ((B₀).θ l j : ℝ) * t) := by
  obtain ⟨D, cf, π, hw, hd⟩ := interposed_inputs L L' G hs he h F q hc K hz M hx hm hy
    (fun i => x i.1 ⊠ a i.2) y (fun i => h₁ i.1 i.2) h₂
  refine ⟨D, cf, π, hw, ?_⟩
  have hp (i : Slot (layout m) × Slot (layout m')) :
      (insert₀) (x i.1 ⊠ a i.2).toCell =
        (x i.1).toCell ⊠ cellO (b.env s p) M.post ⊠ (a i.2).toCell :=
    (congrArg (insert₀) (Zone.toCell_pack (x i.1) (a i.2))).trans
      (interpose_pair M.post (x i.1).toCell (a i.2).toCell)
  rintro (i | j)
  · exact (congrArg (PriceChange.cell (W := b.env s p) (p' := p') (R := joint) he)
      (hp i).symm).trans (hd (.inl i))
  · exact hd (.inr j)

end PriceChange
end
end SectionConjecture.LogBound
