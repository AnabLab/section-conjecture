import SectionConjecture.LogBound.ArcCharts.Constant
import SectionConjecture.LogBound.NominatedFrames.Transition
import SectionConjecture.LogBound.FlagChanges.Partitions
import SectionConjecture.LogBound.TapCoordinates.Sites

/-!
# Return the arc to its designated split presentation

Sections 16 and 21. On the arc the two roots agree. The
cycle basis and the generator of the roots of unity may both
change. Undo them once, before choosing a reference or a tap.
-/

namespace SectionConjecture.LogBound.ArcCharts

noncomputable section


open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations FlagChanges

variable {K : Region} {Z : Systems}



open OAI.NumberTheory.Transcendence.PadicSchanuel
open NominatedFrames JointFlags
variable {S : Polylogarithm.Shape} {A L : Type} [AddCommGroup A] [Field L]
    {Y : A} {y : S.Q → Lˣ}
    {I : Type} (E : Z.duplicate.α ≃ I × S.Pin)
    (R : Ingress Z K h d) (r a : NominatedFrames.Chart Z K h S Y y)

/-- From any chart back to the originally specified moving
diagram, fixing the other scalar variables. -/
def back : Transition (view E R r a) R where
  moving := a.raw r
  torus := (TorusActions.copies S E r.torus a.torus).symm
  others := fixed Z K
  frame := a.frame r
  carries := fun _ => Iff.rfl
  coeff x := (TorusActions.copies S E r.torus a.torus).symm_apply_apply
    (R.coeff (pull R r a x))
  poly x := by
    let z := R.poly (pull R r a x)
    change z = (a.frame r).act d ((r.frame a).act d z)
    rw [NominatedFrames.Chart.through]
    exact ((r.frame r).act d).injective (r.through r r z).symm

/-- The two sections of the division fibre have the same root.
In particular no congruence precision is lost when returning. -/
theorem shift (hr : a.path.root = r.path.root) : (back E R r a).frame.c = 0 := by
  change a.path.shift r.path = 0
  apply a.path.basis.inj
  rw [map_zero]
  exact add_left_cancel ((a.path.shift_eq r.path).trans
    (hr.trans (add_zero _).symm))

/-- Equal restrictions correspond under the induced change on
characters, independently of the coordinate labels of the quotient. -/
theorem corresponding {B D : Type} [AddCommGroup B] [AddCommGroup D]
    {U : AddSubgroup B} {V : AddSubgroup D} {e : B ≃+ D}
    (he : Carries e U V) : TapCoordinates.Matches (characters e) U V := by
  intro x y
  let X : JointFlags.Labels B Unit := fun _ => x
  let Y : JointFlags.Labels B Unit := fun _ => y
  have h : labels he.restrict Unit (restrict U X) = labels he.restrict Unit (restrict U Y) ↔
      restrict U X = restrict U Y := (labels he.restrict Unit).injective.eq_iff
  rw [natural he X, natural he Y, restrict_eq, restrict_eq] at h
  exact ⟨fun z => h.mpr (fun _ => z) (), fun z => h.mp (fun _ => z) ()⟩

/-- Use a single permutation of the full alphabet at every tap. -/
def chart (s : ℕ) :=
  characters ((back E R r a).change s (origin h d)).both

/-- Exact agreement with each of the five flags of the fixed diagram. -/
theorem agreement (hr : a.path.root = r.path.root) (s : ℕ) (j : Test) (i : ℕ) :
    TapCoordinates.Matches (chart E R r a s)
      (((view E R r a).central.registers s (origin h d)).reference j i)
      ((R.central.registers s (origin h d)).reference j i) :=
  corresponding (all s (back E R r a) (shift E R r a hr) rfl j i)

end
end SectionConjecture.LogBound.ArcCharts
