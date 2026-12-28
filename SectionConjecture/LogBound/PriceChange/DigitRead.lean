import SectionConjecture.LogBound.PriceChange.DigitLayout

/-!
# Reading the fixed layout at a sample

Trmean 53–88 and trcal 449–478. After selection only the equality
of the reference and the two pre-gate points has to be checked.
The chosen coordinates are kept even at the unused references.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.DigitLayout

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit FlagTests LeafLinks

variable [OperatorBounds] {ι I J R : Type} {X M Y : Reg ι}
    {v : I × J → List ℝ} {r : R → List ℝ}
    (a : DigitLayout X M Y v r) {pick : R}
    {x : I × J → UniformPoint (X.prod Y)} {ref : UniformPoint (X.prod Y)}
    {C : PriceSystem ι}

/-- The point equations at one price system. Both the motion and
the scalar are read before applying any gate. -/
def Matches (x : I → Hall C (X.safe C.mood)) (y : J → Hall C (Y.safe C.mood))
    (pick : R) (ref : Hall C ((X.prod Y).safe C.mood)) : Prop :=
  a.y pick C = ref ∧
  ∀ l, (a.digits l).point C (Sum.elim v r l).get =
    interposeHall (X := X.safe C.mood) (Y := Y.safe C.mood) (M.safe C.mood)
      (Sum.elim (fun i => x i.1 ⊠ y i.2) (fun j => a.y j C) l)

variable {a}

theorem Represents.matchesAt (h : a.Represents x pick ref) (L : FlagTemplateLaws C)
    {x₀ : I → Hall C (X.safe C.mood)} {y₀ : J → Hall C (Y.safe C.mood)}
    (hp : ∀ i j, x (i, j) C = x₀ i ⊠ y₀ j)
    {z : Hall C ((X.prod Y).safe C.mood)} (hz : ref C = z) : a.Matches x₀ y₀ pick z := by
  refine ⟨(congrFun h.1 C).trans hz, fun l => ?_⟩
  rw [h.2 C L]
  cases l with
  | inl i => exact congrArg (interposeHall (X := X.safe C.mood)
      (Y := Y.safe C.mood) (M.safe C.mood)) (hp i.1 i.2)
  | inr => rfl

variable {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, ThermalPrice.Thermal (b.t i)}

local notation "cp" => PriceSystem.arch b s p

theorem Matches.columns {x₀ : I → Hall (cp) (X.safe b.arch)}
    {y₀ : J → Hall (cp) (Y.safe b.arch)}
    {z : Hall (cp) ((X.prod Y).safe b.arch)} (h : a.Matches x₀ y₀ pick z)
    (l : (I × J) ⊕ R) :
    Sum.elim (fun i => (x₀ i.1).toCell ⊠
        cellO (b.env s p) (M.post b.climate) ⊠ (y₀ i.2).toCell)
      (fun j => interpose (W := b.env s p) (X := X.post b.climate)
        (Y := Y.post b.climate) (M.post b.climate) (a.y j (cp)).toCell) l =
      ((a.digits l).point (cp) (Sum.elim v r l).get).toCell := by
  rw [h.2 l, interposeHall_toCell]
  cases l with
  | inr => rfl
  | inl i =>
    let f := interpose (W := b.env s p) (X := X.post b.climate)
      (Y := Y.post b.climate) (M.post b.climate)
    have hp := congrArg f (Zone.toCell_pack (x₀ i.1) (y₀ i.2))
    have hi := interpose_pair (W := b.env s p) (X := X.post b.climate)
      (Y := Y.post b.climate) (M.post b.climate) (x₀ i.1).toCell (y₀ i.2).toCell
    exact (hp.trans hi).symm

end
end SectionConjecture.LogBound.PriceChange.DigitLayout
