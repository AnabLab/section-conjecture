import SectionConjecture.LogBound.PriceChange.ValuedOrder
import SectionConjecture.LogBound.MarkedWindows.TemplateProducts
import SectionConjecture.LogBound.TemplateWires.Labels

/-!
# The recorded preparations on the receiver register

Trmean 53–88, trwindow 209–221 and addendum Proposition 38 (W3),
(W4) and uniformity. Read the arithmetic binary configurations on
the clock's original day. Their additive groups give exactly the
same shears on the receiver, including all passive copies and the
belt. The recorded preparation is unchanged by the local prices.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.FixedPorts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Circuit Schanuel.Presentation Schanuel.Window
open Tensor PadicSchanuel.LocalWeights PadicSchanuel.LatticeGeometry
open Schanuel.ShiftedLattice OAI.Analysis FlagTests PlacementMean
open scoped ValuedScan Classical

variable (X : Reg ℕ) (τ : ℕ → ℕ) [HasFullValueGroup] {b : ChargeScale ℕ}
    (k : DenseValueField)

local notation "Z" => Reg.safe (atDays X τ) (ChargeScale.frost b k)

variable (P : ℕ) [NeZero P] (m : ℕ → ℕ) [∀ i, NeZero (m i)]

/-- The receiver order is the original belt order and the existing
`valuedPad` order on the passive copies. -/
def valuedOrder (q l : ℕ) : row X P m q (τ l) ≃
    ((belt P (fun v => m (τ v))).prod (Z ◇ ampR Z q).toReg) l :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (valuedPad X τ (b := b) k l q))

private theorem valued_swap (l q : ℕ) (j : Slot q) (x : pad X q (τ l)) :
    valuedPad X τ (b := b) k l q (swap X q j (τ l) x) =
      PlacementMean.gatePorts Z q j l (valuedPad X τ (b := b) k l q x) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    cases j with
    | inl j => exact congrArg (fun y => (y, valuedPad X τ (b := b) k l q x.2)) (ih j x.1)
    | inr j => exact congrArg (fun y => (valuedPad X τ (b := b) k l q x.2, y)) (ih j x.1)

private theorem valued_spread (f : ∀ i, Equiv.Perm (X i × X i))
    (l q : ℕ) (x : X (τ l) × pad X q (τ l)) :
    ((Equiv.refl _).prodCongr (valuedPad X τ (b := b) k l q))
        (spread X f q (τ l) x) =
      PlacementMean.extendPorts (A := Z) (B := Z) (fun v => f (τ v)) q l
        (((Equiv.refl _).prodCongr (valuedPad X τ (b := b) k l q)) x) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    let e := Equiv.prodAssoc (X (τ l)) ((ampR Z q) l) ((ampR Z q) l)
    exact congrArg (fun z => e (z, valuedPad X τ (b := b) k l q x.2.2)) (ih (x.1, x.2.1))

variable {γ : Type} {g : γ → ℕ} (D : ∀ a, Fin (g a) → Reg ℕ)
    (cf : ∀ a j i, GHZ.Config (D a j i)) (φ : ∀ a i, X i ≃ ∀ j, D a j i)

/-- The receiver preparation uses the additive groups of the very
same binary labels. There is no new choice of digit coordinates. -/
def valuedTemplates (q : ℕ) (a : γ × Option (Slot q × List Bool)) (l : ℕ) :
    Equiv.Perm (((belt P (fun v => m (τ v))).prod (Z ◇ ampR Z q).toReg) l) :=
  (Equiv.refl _).prodCongr
    (PlacementMean.expansionPorts (A := Z) (B := Z)
      (ValuedProducts.shearPorts (X := Z)
        (D := fun j => (atDays (D a.1 j) τ).safe (ChargeScale.frost b k))
        (fun v => φ a.1 (τ v)) (fun j v => TemplateWires.bits (cf a.1 j (τ v)))) q a.2 l)

/-- The actual arithmetic preparation becomes the valued template
permutation in the existing receiver order, at the same raw day. -/
theorem map_valued_templates (q : ℕ) (a : γ × Option (Slot q × List Bool))
    (l : ℕ) (x : row X P m q (τ l)) :
    valuedOrder X τ (b := b) k P m q l (templates X P m D cf φ q a (τ l) x) =
      valuedTemplates X τ (b := b) k P m D cf φ q a l (valuedOrder X τ (b := b) k P m q l x) := by
  rcases a with ⟨a, _ | ⟨j, v⟩⟩
  · rfl
  let f := chordPorts (φ a) (fun r i => (cf a r i).shear) v
  have h := valued_spread X τ (b := b) k f l q x.2
  have shear : ValuedProducts.shearPorts (X := Z)
      (D := fun j => (atDays (D a j) τ).safe (ChargeScale.frost b k))
      (fun i => φ a (τ i)) (fun j i => TemplateWires.bits (cf a j (τ i))) v =
      fun i => f (τ i) := by
    simp only [ValuedProducts.shearPorts, TemplateWires.agreement]
    rfl
  simp only [valuedTemplates, PlacementMean.expansionPorts,
    PlacementMean.leafPorts, shear]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · have hh := congrArg Prod.fst h
    exact hh
  · have hh := congrArg Prod.snd h
    exact (valued_swap X τ (b := b) k l q j (spread X f q (τ l) x.2).2).trans
      (congrArg (PlacementMean.gatePorts Z q j l) hh)

section Design

variable (B : OperandLetters.Design) (A : ∀ a, Fin (B.g a) → Reg ℕ)
    (config : ∀ a j i, GHZ.Config (A a j i))
    (coords : ∀ a i, X i ≃ ∀ j, A a j i)

/-- Read the recorded preparation through its original arithmetic
leg. Pulling that leg back to the receiver gives the valued shear,
without a hypothesis comparing two independently chosen permutations. -/
theorem valuedPrep_eq (l : ℕ) {Y : Type}
    (leg : row X P m B.q (τ l) ≃ Y) (a : B.I ⊕ B.J) (r : Slot B.q × List Bool) :
    ((valuedOrder X τ (b := b) k P m B.q l).symm.trans leg).symm.permCongr
        (prep X P m B A config coords (τ l) leg (OperandLetters.letter (a, some r))) =
      valuedTemplates X τ (b := b) k P m A config coords B.q (a, some r) l := by
  have hr : rows X P m B A config coords (OperandLetters.letter (a, some r)) (τ l) =
      templates X P m A config coords B.q (a, some r) (τ l) := by
    cases a <;> rfl
  apply Equiv.ext
  intro x
  simp only [prep, hr, Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.symm_apply_apply]
  simpa only [Equiv.apply_symm_apply] using
    map_valued_templates X τ (b := b) k P m A config coords B.q (a, some r) l
      ((valuedOrder X τ (b := b) k P m B.q l).symm x)

/-- The same preparation identity after the final active-register
bijection. Its right side is exactly the permutation required by
`FrozenLeaves.prep_eq`, including the identity on the original belt. -/
theorem valuedPrep_transport (l : ℕ) {Y : Type} {R : Reg ℕ}
    (π : ∀ i, (Z ◇ ampR Z B.q).toReg i ≃ R i)
    (leg : row X P m B.q (τ l) ≃ Y) (a : B.I ⊕ B.J) (r : Slot B.q × List Bool) :
    let order := (valuedOrder X τ (b := b) k P m B.q l).trans
      ((Equiv.refl ((belt P (fun v => m (τ v))) l)).prodCongr (π l))
    (order.symm.trans leg).symm.permCongr
        (prep X P m B A config coords (τ l) leg (OperandLetters.letter (a, some r))) =
      (Equiv.refl _).prodCongr
        ((π l).permCongr (PlacementMean.expansionPorts (A := Z) (B := Z)
          (ValuedProducts.shearPorts (X := Z)
            (D := fun j => (atDays (A a j) τ).safe (ChargeScale.frost b k))
            (fun v => coords a (τ v))
            (fun j v => TemplateWires.bits (config a j (τ v)))) B.q (some r) l)) := by
  let out := (Equiv.refl ((belt P (fun v => m (τ v))) l)).prodCongr (π l)
  have h := valuedPrep_eq X τ (b := b) k P m B A config coords l leg a r
  apply Equiv.ext
  intro x
  have hx := congrArg (fun e => out (e (out.symm x))) h
  simpa only [valuedTemplates, out, Equiv.permCongr_apply, Equiv.trans_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.prodCongr_apply,
    Equiv.prodCongr_symm, Prod.map_apply', Equiv.refl_symm, Equiv.refl_apply] using hx

open FullRows

/-- Apply the preparation comparison to the actual arithmetic window,
with its bank leg and original placement. The motion and terminal
matrices do not change the recorded preparation or its receiver order. -/
theorem window_valued_prep (l : ℕ) {R : Reg ℕ}
    (π : ∀ i, (Z ◇ ampR Z B.q).toReg i ≃ R i) (pp : Fin P) (t ε : ℝ)
    {J F : Type} [Fintype J] [Field F] [NumberField F]
    (u : B.I → (Block (bank X P m t ε B.q (τ l)).W.gen.portLayout J F)ˣ)
    (last : Bool → (Block (bank X P m t ε B.q (τ l)).W.gen.portLayout J F)ˣ)
    (a : B.I ⊕ B.J) (r : Slot B.q × List Bool) :
    let order := (valuedOrder X τ (b := b) k P m B.q l).trans
      ((Equiv.refl ((belt P (fun v => m (τ v))) l)).prodCongr (π l))
    (order.symm.trans (leg X P m t ε B.q (τ l))).symm.permCongr
        ((window X P m B A config coords (τ l) pp t ε u last).placement.prep a r) =
      (Equiv.refl _).prodCongr
        ((π l).permCongr (PlacementMean.expansionPorts (A := Z) (B := Z)
          (ValuedProducts.shearPorts (X := Z)
            (D := fun j => (atDays (A a j) τ).safe (ChargeScale.frost b k))
            (fun v => coords a (τ v))
            (fun j v => TemplateWires.bits (config a j (τ v)))) B.q (some r) l)) :=
  valuedPrep_transport X τ (b := b) k P m B A config coords l π
    (leg X P m t ε B.q (τ l)) a r

end Design

end
end SectionConjecture.LogBound.PriceChange.FixedPorts
