import SectionConjecture.LogBound.RegisterMatch.Layout

/-!
# Automorphisms of the remaining columns

Section 18 and Addendum `prop:L202` (2). Read both copies
of the output in their own monomial coordinates before applying
the same substitution. All other columns have offset S.D.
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

variable (a c : TorusActions.Endpoint (2 ^ K.len) y)

/-- Output coordinates in their polynomial basis. -/
def basis (K : Region) : Columns Z.output.α K ≃+ (Mon S.Q d₀ → Word K) where
  toFun z := z ∘ b.coeff
  invFun z := z ∘ b.coeff.symm
  left_inv z := funext fun i => congrArg z (b.coeff.apply_symm_apply i)
  right_inv z := funext fun i => congrArg z (b.coeff.symm_apply_apply i)
  map_add' _ _ := rfl

/-- Output action in the given basis. -/
def rewriteOutput : AddAut (Columns Z.output.α K) :=
  (b.basis K).trans ((column (a.ratio c) d₀ (a.offsets c)).trans (b.basis K).symm)

/-- One scaling on every degree-zero variable. -/
def scale : AddAut (Word K) := factor (a.ratio c ^ S.D)

/-- All the remaining changes use exactly the same weights and roots. -/
def others : Others Z.shape K where
  eqs := AddEquiv.piCongrRight fun _ => scale a c
  c := scale a c
  x := AddEquiv.piCongrRight fun _ => scale a c
  n := AddEquiv.piCongrRight fun _ => scale a c
  o := b.rewriteOutput a c

omit [Fintype I] [DecidableEq I] in
/-- Read any scalar input position on either side. -/
theorem read_row (x : Z.shape.short K) (i : Row Z) :
    row ((b.others a c).short x) i = (a.ratio c).val ^ S.D * row x i := by
  rw [← Units.val_pow_eq_pow_val]
  rcases i with _ | (i | i) <;> rfl

omit [Fintype I] [DecidableEq I] in
/-- Read the whole output on either side. -/
theorem read_output (x : Z.shape.short K) :
    b.basis K ((b.others a c).short x).2.2.2 =
      column (a.ratio c) d₀ (a.offsets c) (b.basis K x.2.2.2) :=
  (b.basis K).apply_symm_apply (column (a.ratio c) d₀ (a.offsets c) (b.basis K x.2.2.2))

end Layout

end
end SectionConjecture.LogBound.RegisterMatch
