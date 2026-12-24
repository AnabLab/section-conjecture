import SectionConjecture.LogBound.FlagChanges.Carries
import SectionConjecture.LogBound.MarkedWires.Raw

/-!
# Independent changes on the unsplit input columns

Lemma 20.2 (`lem:nominated`). Separate the equation columns within the kernel of the scalar projection.
-/

namespace SectionConjecture.LogBound.FlagChanges

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires

variable {S : Shape} {K : Region}
variable {m s : ℕ} {ν : Request h d} {a a' : Central S K h d}

/-- Restrict the ambient change to a pair of corresponding subgroups. -/
def Carries.restrict {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {e : A ≃+ B} {U : AddSubgroup A} {V : AddSubgroup B} (hu : Carries e U V) :
    U ≃+ V := (e.addSubgroupMap U).trans (AddEquiv.addSubgroupCongr hu.eq)

/-- Before taking the polynomial quotient only the scalar entries
have been set to zero. The whole source and the equations survive. -/
def unpack (a : Central S K h d) : a.project.ker ≃+ a.raw × Columns S.equations.α K where
  __ := a.rawValues
  invFun y := a.core y.1 y.2
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (show x.val.val.2 = 0 from x.property).symm
  right_inv _ := rfl

/-- An automorphism on each of the remaining columns. The
constant, both input slots and the output all act on their
own blocks and are shared between the two registers. -/
structure Others (S : Shape) (K : Region) where
  eqs : AddAut (Columns S.equations.α K)
  c : AddAut (Word K)
  x : AddAut (Columns S.inputs.α K)
  n : AddAut (Columns S.inputs.α K)
  o : AddAut (Columns S.output.α K)

/-- The common change on the scalar part of both registers. -/
def Others.short (u : Others S K) : AddAut (S.short K) :=
  u.c.prodCongr (u.x.prodCongr (u.n.prodCongr u.o))

/-- On the displayed kernel, change the raw variables and carry
the equation coordinates along. -/
def reindex {e : AddAut (Columns S.source.α K)} (he : Carries e a.raw a'.raw)
    (u : Others S K) : a.project.ker ≃+ a'.project.ker :=
  (unpack a).trans ((he.restrict.prodCongr u.eqs).trans (unpack a').symm)

end
end SectionConjecture.LogBound.FlagChanges
