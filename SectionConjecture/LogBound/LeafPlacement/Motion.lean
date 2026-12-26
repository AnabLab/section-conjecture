import SectionConjecture.LogBound.BoundaryCosts.GroupedCharts

/-!
# The simultaneous action at a physical leaf

Trperiod, construction of the two operands. Retain the row and
mode permutations when collecting all moving factors at a leaf.
The input with those factors turned off is independent of phase.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafPlacement

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT
open HodgeBounds VolumeComparison
open scoped Alphabet unitInterval

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι}
    [Digit] {P : SeedTable} {X : Type} [PeriodBounds.Alphabet X] {p : Pile}

/-- Transport a motion to the register used by the next gate. -/
def onRows {A B : Reg ι} (e : ∀ i, A i ≃ B i) (g : ArithmeticPlans.Action C A) :
    ArithmeticPlans.Action C B :=
  let h : Mov (A.safe C.mood) (B.safe C.mood) := Mov.perm e
  (h.inv.seq g).seq h

omit [Digit] in
theorem onRows_act {A B : Reg ι} (e : ∀ i, A i ≃ B i) (g : ArithmeticPlans.Action C A)
    (x : Hall C (A.safe C.mood)) :
    (onRows (B := B) e g).act C (run (AdmissibleGate.perm e) x) =
      run (AdmissibleGate.perm e) (g.act C x) := by
  unfold onRows
  rw [Mov.act_seq, Mov.act_seq, ← Mov.act_perm, Mov.act_inv_act, Mov.act_perm]

variable (K : ArithmeticPlans ι) (g : K.GateEvaluation P (ArithmeticPlans.Action C))

/-- All gates of the leaf use the same evaluation, also at tensor nodes. -/
def motion : {Y : Type} → [PeriodBounds.Alphabet Y] → {q : Pile} →
    SeedLeaf P Y q → ArithmeticPlans.Action C (K.table Y q)
  | _, _, _, @SeedLeaf.known (_) _ Y (_) q _ => Mov.ident ((K.table Y q).safe C.mood)
  | _, _, _, .shot j _ => onRows (C := C) (B := K.table (P.M j × P.E j) .one) (A := K.slot P j) (K.serve P j) (g j)
  | _, _, _, @SeedLeaf.tensor (_) _ Y Z (_) (_) p q a b =>
    onRows (C := C) (B := K.table (Y × Z) (.join p q))
      (A := (K.table Y p).prod (K.table Z q)) (K.join Y Z p q)
      ((motion a).par (motion b))
  | _, _, _, @SeedLeaf.perm (_) _ Y W (_) (_) q e a =>
    onRows (C := C) (B := K.table W q) (A := K.table Y q) (K.send q e) (motion a)

/-- The same leaf with identity gates, including all static shifts and mode origins. -/
def before (C : PriceSystem ι) (a : SeedLeaf P X p) : Hall C ((K.table X p).safe C.mood) :=
  K.dine C (P := P) (fun _ => Mov.ident _) (.leaf a)

/-- Executing the collected motion on the fixed input recovers the actual leaf. -/
theorem motion_act (a : SeedLeaf P X p) :
    (motion K g a).act C (before K C a) = K.dine C g (.leaf a) := by
  unfold before
  induction a with
  | known p e =>
    erw [motion, Mov.act_ident, K.dine_known (p := p) (e := e)]
  | shot i e =>
    erw [motion, K.dine_shot (j := i) (e := e),
      K.dine_shot (j := i) (e := e), Mov.act_ident, onRows_act]
  | tensor a b ha hb =>
    erw [motion, K.dine_tensor (a := .leaf a) (b := .leaf b),
      K.dine_tensor (a := .leaf a) (b := .leaf b), onRows_act, Mov.act_par, ha, hb]
  | perm e a ha =>
    erw [motion, K.dine_perm (a := .leaf a) (e := e),
      K.dine_perm (a := .leaf a) (e := e), onRows_act, ha]

end
end SectionConjecture.LogBound.LeafPlacement
