import SectionConjecture.LogBound.LeafPlacement.Layout
import SectionConjecture.LogBound.LeafPlacement.Motion

/-!
# Distributing the moving seed through the fixed geodesic tree

Proof-NativePanel §4. A layout may be fixed before the replica and
phase are known. On each occurrence evaluate the collected motion
on the input with all gates off.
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

variable (a : SeedTree P X p) {w : Rope Unit Unit}

omit [OperatorBounds] in
/-- The layout is also available directly from the menu. -/
theorem layout_menu : layout a.menu = layout a :=
  layout_map a SeedLeaf.form

/-- Read a leaf in the alphabet fixed before specializing the preparation. -/
def atSlot (h : layout a = w) (i : Slot w) : SeedLeaf P X p :=
  entry a (h.symm ▸ i)

variable (K : ArithmeticPlans ι) (g : K.GateEvaluation P (ArithmeticPlans.Action C))

private theorem read_meal :
    a.read (pure ()) (fun x => K.dine C g (.leaf x)) = K.dine C g a := by
  induction a with
  | leaf => rfl
  | seg t a b ha hb =>
    have ht : t = fun _ => t () := by funext x; cases x; rfl
    rw [ht, Rope.read, tendsto_const_nhds.limUnder_eq, ha, hb]
    exact (K.dine_blend C g (t ()) a b).symm

/-- The same alphabet and chord parameters work for every gate evaluation. -/
theorem meal (h : layout a = w) :
    (tree w).value (fun i => (motion K g (atSlot a h i)).act C
      (before K C (atSlot a h i))) = K.dine C g a := by
  subst w
  simp only [motion_act]
  exact (value a (fun x => K.dine C g (.leaf x))).trans (read_meal a K g)

/-- Installing the registers passes through all the geodesics. -/
theorem install {Z : Type*} [MetricSpace Z] [Space Z] (h : layout a = w)
    (f : Hall C ((K.table X p).safe C.mood) → Z) (hf : Isometry f) :
    (tree w).value (fun i => f ((motion K g (atSlot a h i)).act C
      (before K C (atSlot a h i)))) = f (K.dine C g a) :=
  (PlacementMean.carry (tree w) hf _ _ (fun _ => rfl)).trans (congrArg f (meal a K g h))

end
end SectionConjecture.LogBound.LeafPlacement
