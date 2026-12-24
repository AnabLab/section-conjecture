import SectionConjecture.LogBound.RegisterMatch.Layout

/-!
# Recover all original wires

Section 16 (`sec:merge`) and Lemma 20.2. No information is
discarded by passing to the two ambient frames before imposing
the graph condition.
-/

namespace SectionConjecture.LogBound.RegisterMatch

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

namespace Layout

variable (b : Layout Z S I d₀)

/-- The full moving component at the input. -/
def moving (u : Register Z K) : Columns Z.moving.α K :=
  fun i => u.1.1.1 (.inl i)

/-- Recover a short register from its scalar vector and output. -/
theorem short_ext (x z : Z.shape.short K) (h : row x = row z)
    (ho : x.2.2.2 = z.2.2.2) : x = z :=
  Prod.ext (congrFun h (.inl ())) (Prod.ext
    (funext fun i => congrFun h (.inr (.inl i))) (Prod.ext
      (funext fun i => congrFun h (.inr (.inr i))) ho))

omit [Fintype I] [DecidableEq I] in
/-- Recover the unrestricted row and output on each side. -/
theorem recover_side {u v : Register Z K}
    (hc : b.scalars u = b.scalars v) (ho : b.outputs u = b.outputs v) (j : Bool) :
    side u j = side v j := by
  apply short_ext
  · funext i
    have he := congrFun hc (b.slots.symm (.inr (j, i)))
    simpa only [scalars, Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inr] using he
  · funext i
    have he := congrFun (congrFun ho (b.sides.symm j)) (b.coeff.symm i)
    simpa only [outputs, Equiv.apply_symm_apply] using he

/-- The raw moving input and the combined scalar wire determine
every entry, even before imposing the moving restrictions. -/
theorem recover {u v : Register Z K} (hm : moving u = moving v)
    (hw : b.scalarWire u = b.scalarWire v) : u = v := by
  obtain ⟨hc, hd, ho⟩ := PolynomialFrames.reflect S b.positive b.anchor b.dup
    (b.scalars u) (duplicate u) (b.outputs u) b.degree.le hw
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (b.recover_side hc ho false))
    (b.recover_side hc ho true)
  · funext i
    cases i with
    | inl i => exact congrFun hm i
    | inr i => exact congrFun hd i
  · funext i
    have he := congrFun hc (b.slots.symm (.inl i))
    simpa only [scalars, Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inl] using he

end Layout

end
end SectionConjecture.LogBound.RegisterMatch
