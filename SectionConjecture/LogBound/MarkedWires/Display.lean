import SectionConjecture.LogBound.MarkedWires.Columns

/-!
# The coefficient presentation before choosing a request

Section 16 (`sec:merge`). The scalar summand splits. The projection to polynomials need only be onto.
-/

namespace SectionConjecture.LogBound.MarkedWires

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

variable {S : Shape} {K : Region}

/-- Only the central conditions and the polynomial quotient
are needed from the combined source. Its kernel may include
the full diagonal coefficient group. -/
structure Central (S : Shape) (K : Region) (h d : ℕ) where
  raw : AddSubgroup (Columns S.source.α K)
  poly : raw →+ Ranks.Block h d K.len
  onto : Function.Surjective poly

namespace Central

variable (a : Central S K h d)

/-- Leave the equation inputs and the entire scalar part free. -/
def displayed : AddSubgroup (S.long K) :=
  (a.raw.prod (⊤ : AddSubgroup (Columns S.equations.α K))).prod ⊤

/-- Read the scalar list from the unrestricted factor. -/
def project : a.displayed →+ S.short K :=
  (AddMonoidHom.snd _ _).comp a.displayed.subtype

/-- The scalar lift has zero source coordinates and zero equations. -/
def lift : S.short K →+ a.displayed :=
  (AddMonoidHom.inr _ _).codRestrict a.displayed
    fun _ => ⟨⟨a.raw.zero_mem, trivial⟩, trivial⟩

/-- Record the polynomial and equation coefficients once the
scalar list has been set to zero. -/
def rawValues : a.project.ker →+ a.raw × Columns S.equations.α K where
  toFun x := (⟨x.val.val.1.1, x.val.property.1.1⟩, x.val.val.1.2)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction to the first two blocks on the kernel loses
no admissible input. -/
theorem surj : Function.Surjective a.rawValues := by
  rintro ⟨x, y⟩
  exact ⟨⟨⟨((x.val, y), 0), ⟨⟨x.property, trivial⟩, trivial⟩⟩, rfl⟩, rfl⟩

/-- The map to the full polynomial list and the equations. -/
def values : a.project.ker →+ Ranks.Block h d K.len × Columns S.equations.α K :=
  (a.poly.prodMap (AddMonoidHom.id _)).comp a.rawValues

/-- Surjectivity holds with the equation entries prescribed. -/
theorem values_onto : Function.Surjective a.values := by
  rintro ⟨x, y⟩
  obtain ⟨b, rfl⟩ := a.onto x
  obtain ⟨c, hc⟩ := a.surj (b, y)
  exact ⟨c, by rw [values, AddMonoidHom.comp_apply, hc]; rfl⟩

/-- The presentation used for the common diagram and for the
arc. Both registers in this presentation use the original band. -/
def coefficients : Coefficients h d where
  bits := K.len
  A := S.long K
  C := Word K
  X := Columns S.inputs.α K
  O := Columns S.output.α K
  I := Columns S.equations.α K
  displayed := a.displayed
  project := a.project
  lift := a.lift
  section_lift _ := rfl
  coeff := a.values
  onto := a.values_onto

end Central

end
end SectionConjecture.LogBound.MarkedWires
