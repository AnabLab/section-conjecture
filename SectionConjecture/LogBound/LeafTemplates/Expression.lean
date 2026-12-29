import SectionConjecture.LogBound.LeafTemplates.Widths

/-!
# Templates of the actual pre-gate points

Trmean 37–109. Resolve the shifts and the permutations of every
static seed. At a shot retain its warm expression and put the mode
and message registers at their origins.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafTemplates

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Circuit Presentation
open HodgeBounds TapTemplates ValuedProducts
open AdmissibleGate AdmissibleGate.PermTrace
open scoped Alphabet


open LeafPlacement

variable [OperatorBounds] [Digit] {ι : Type} {P : SeedTable}
    {X : Type} [PeriodBounds.Alphabet X] {q : Pile}
    (K : ArithmeticPlans ι) (C : PriceSystem ι)
    (hw : ∀ Y : Type, ∀ [PeriodBounds.Alphabet Y], ((K.row Y).safe C.mood).Warm)

include hw

/-- The static expression contributes exactly the widths of its tiles. -/
theorem warm (a : SeedExpr X) :
    Prefixes (K.warm C a) (heat K.k a.form) := by
  induction a with
  | tile X t =>
    rw [K.warm_tile]
    exact Prefixes.digit _ (hw X)
  | tensor a b ha hb =>
    rw [K.warm_tensor]
    exact Prefixes.permute (Prefixes.prod ha hb) _
  | perm e a ha =>
    rw [K.warm_perm]
    exact ha.permute _

/-- The ordered widths of all static factors of a leaf, including the
argument behind every shot. There is a single permutation for the product. -/
theorem seed (a : SeedLeaf P X q) :
    Prefixes (before K C a) (widths K.k a.form) := by
  unfold before
  induction a with
  | known q a =>
    erw [K.dine_known (p := q) (e := a)]
    have h := Prefixes.prod (warm K C hw a) (Prefixes.origin C ((K.modes q).safe C.mood))
    rw [List.append_nil] at h
    exact h
  | shot j a =>
    erw [K.dine_shot (j := j) (e := a), Mov.act_ident]
    have h := Prefixes.prod (Prefixes.prod (Prefixes.origin C ((K.row (P.M j)).safe C.mood))
      (warm K C hw a)) (Prefixes.origin C (K.M.safe C.mood))
    rw [List.nil_append, List.append_nil] at h
    exact h.permute _
  | tensor a b ha hb =>
    erw [K.dine_tensor (a := .leaf a) (b := .leaf b)]
    exact Prefixes.permute (Prefixes.prod ha hb) _
  | perm e a ha =>
    erw [K.dine_perm (a := .leaf a) (e := e)]
    exact ha.permute _

end
end SectionConjecture.LogBound.LeafTemplates
