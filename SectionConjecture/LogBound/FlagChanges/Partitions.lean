import SectionConjecture.LogBound.FlagChanges.Aligned
import SectionConjecture.LogBound.FlagChanges.Unpack
import SectionConjecture.LogBound.JointFlags.Labels

/-!
# Quotient labels and restriction classes for different registers

Section 21.7 (`sec:fivechecks`) and Proposition `prop:partitions` of the Addendum.
-/

namespace SectionConjecture.LogBound.FlagChanges

noncomputable section

open Flags JointFlags

variable {A B I : Type} [AddCommGroup A] [AddCommGroup B]

/-- Transport characters between possibly different groups. -/
def characters (e : A ≃+ B) : AddChar A ℂ ≃ AddChar B ℂ where
  toFun x := x.compAddMonoidHom e.symm.toAddMonoidHom
  invFun y := y.compAddMonoidHom e.toAddMonoidHom
  left_inv x := by
    refine AddChar.ext _ _ fun a => ?_
    exact congrArg x (e.symm_apply_apply a)
  right_inv y := by
    refine AddChar.ext _ _ fun b => ?_
    exact congrArg y (e.apply_symm_apply b)

/-- Act once per position, with no dependence on the test or level. -/
def labels (e : A ≃+ B) (I : Type) : Labels A I ≃ Labels B I :=
  Equiv.piCongrRight fun _ => characters e

/-- The induced equivalence on a level commutes with restriction. -/
theorem natural {e : A ≃+ B} {U : AddSubgroup A} {V : AddSubgroup B}
    (he : Carries e U V) (x : Labels A I) :
    labels he.restrict I (restrict U x) = restrict V (labels e I x) := by
  funext i
  refine AddChar.ext _ _ fun b => ?_
  exact congrArg (x i) (e.injective
    ((congrArg Subtype.val (he.restrict.apply_symm_apply b)).trans
      (e.apply_symm_apply b.val).symm))

/-- A single permutation of complete inputs works at every
restriction, even when the subgroups themselves change. -/
theorem Aligned.partitions {r t : Registers} {a : Change r t}
    (p : Aligned a) (I : Type) (j : Test) (hj : j ≠ .H) (l : ℕ) :
    ∃ e : Labels (r.reference j l) I ≃ Labels (t.reference j l) I,
      ∀ x : Labels r.AB I, e (restrict (r.reference j l) x) =
        restrict (t.reference j l) (labels a.both I x) :=
  ⟨_, natural (p.all j hj l)⟩

end
end SectionConjecture.LogBound.FlagChanges
