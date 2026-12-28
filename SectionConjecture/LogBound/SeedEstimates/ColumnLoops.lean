import SectionConjecture.LogBound.SeedEstimates.DriveShadows
import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Products

/-!
# A common formula for the two sets of invariant columns

Trmark 155–174. Repeated occurrences have distinct coordinate indices,
including separate vertical coordinates. One line drives all primal
and dual columns. Each cusp coordinate keeps the same first jet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeneratingLine Matrix

variable {O : VariationTuple} {I : Type} [Fintype I] [DecidableEq I]
    (V : TensorPresentation O I) {d : ℕ}

structure ColumnLoops (V : TensorPresentation O I) (d : ℕ) where
  M : Matrix I I ℤ
  v : I → I → ℤ
  path : I → TuplePaths O O.cp O.cp
  det : M.det ≠ 0
  bound : ∀ i j, (M i j).natAbs ≤ d
  fixed : ∀ i, V.InvariantVector (v i)
  drive : ∀ i, V.Drive d (tupleBetti V (path i))
  col : ∀ i, M.col i = (tupleBetti V (path i)).val *ᵥ v i

theorem choose_columns (h : V.CenteredVariation d) : Nonempty (ColumnLoops V d) := by
  obtain ⟨M, v, γ, _, _, det, bound, hc, _⟩ := centered_loops V h
  exact ⟨M, v, γ, det, bound, fun i => (hc i).1, fun i => (hc i).2.1, fun i => (hc i).2.2⟩

variable {F : Type} [Field F] [Algebra F ℂ]
    {c : TupleIndex O → F} {K : Set (TupleIndex O → ℂ)}

def tupleJet (O : VariationTuple) (F : Type) [Field F] : TupleIndex O → F :=
  fun u => if u.2.isSome then 0 else 1

/-- The two sets of columns have the same occurrence types. Choose
the common denominator and all the corrections after combining them. -/
theorem prescribe_both (front : V.CenteredVariation d) (back : V.dual.CenteredVariation d)
    (dense : DenseRange (algebraMap F ℂ)) (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    (compact : IsCompact K) :
    ∃ (p : ColumnLoops V d) (q : ColumnLoops V.dual d) (δ : ℝ)
      (Q : Formula c (tupleJet O F)), 0 < δ ∧
      (∀ j, ClearLoops (O.B j) (fun i => Sum.elim p.path q.path i j) δ) ∧
      Shadows Q K (tupleLoops hc (Sum.elim p.path q.path)) δ := by
  obtain ⟨p⟩ := choose_columns V front
  obtain ⟨q⟩ := choose_columns V.dual back
  exact ⟨p, q, prescribe_tuple hc (Sum.elim p.path q.path) dense (tupleJet O F) compact⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
