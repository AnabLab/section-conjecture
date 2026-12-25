import SectionConjecture.LogBound.MarkedWires.Display

/-!
# Matching the two coefficient copies before taking any quotient

Sections 14, 16 and 19 (`sec:list5`). Keep the moving presentation and the scalar coefficient block on the original registers.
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

/-- Separate the raw moving coordinates from the second copy
of the polynomial coefficients on the scalar side. -/
structure Systems where
  moving : FI
  duplicate : FI
  equations : FI
  inputs : FI
  output : FI

/-- Keep both sets of coordinates ahead of the equation inputs. -/
abbrev Systems.shape (Z : Systems) : Shape :=
  ⟨FI.of (Z.moving.α ⊕ Z.duplicate.α), Z.equations, Z.inputs, Z.output⟩

/-- The central restriction of the moving block with its two
projections. No choice of simultaneous lifts is used. -/
structure Ingress (Z : Systems) (K : Region) (h d : ℕ) where
  allowed : AddSubgroup (Columns Z.moving.α K)
  poly : allowed →+ Ranks.Block h d K.len
  coeff : allowed →+ Columns Z.duplicate.α K
  onto : Function.Surjective poly

namespace Ingress

variable {Z : Systems} (a : Ingress Z K h d)

/-- Impose the equality of the two coefficient lists on the
nose, with the scalar copy on the second block. -/
def diagonal : a.allowed →+ Columns (Z.moving.α ⊕ Z.duplicate.α) K :=
  (Shape.combine K _ _).toAddMonoidHom.comp (a.allowed.subtype.prod a.coeff)

/-- Matching the two copies has no effect on the original
moving variables, including their kernel. -/
theorem injective : Function.Injective a.diagonal := by
  intro x y hxy
  exact Subtype.ext (congrArg Prod.fst ((Shape.combine K _ _).injective hxy))

/-- Identify the graph of the coefficient map with the full
original restriction. -/
def graph : a.allowed ≃+ a.diagonal.range := AddMonoidHom.ofInjective a.injective

/-- The central presentation obtained by restricting to the
diagonal, before imposing conditions on the polynomials. -/
def central : Central Z.shape K h d where
  raw := a.diagonal.range
  poly := a.poly.comp a.graph.symm.toAddMonoidHom
  onto := a.onto.comp a.graph.symm.surjective

/-- The equality criterion on arbitrary pairs of labels. -/
theorem mem_iff (x : Columns Z.moving.α K) (y : Columns Z.duplicate.α K) :
    Shape.combine K _ _ (x, y) ∈ a.central.raw ↔
      ∃ hx : x ∈ a.allowed, a.coeff ⟨x, hx⟩ = y := by
  constructor
  · rintro ⟨b, hb⟩
    have he : (b.val, a.coeff b) = (x, y) := (Shape.combine K _ _).injective hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨b.property, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The polynomial projection on a matched input is unchanged. -/
theorem read (x : a.allowed) :
    a.central.poly (a.graph x) = a.poly x :=
  congrArg a.poly (a.graph.symm_apply_apply x)

end Ingress

end
end SectionConjecture.LogBound.MarkedWires
