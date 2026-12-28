import SectionConjecture.LogBound.SeedEstimates.TensorBlock
import SectionConjecture.LogBound.SeedEstimates.ExcursionBasis
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearRoutesProof

/-!
# One generator name per column across all reference lifts

Use the given column loops in their original order, even when
different starting points require different paths to the section.
The determinant cost is independent of the initial marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix
open SectionConjecture.LogBound.LegendreBlock

variable {O : VariationTuple} {I : Type} [Fintype I] [DecidableEq I]

variable (V : TensorPresentation O I) {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {H : Hall} (a : Marking P H) (f : ∀ j, Pass H (O.U j))
    (δ : ∀ x ∈ P.landing, O.Same O.cp (compositeMark O a f x))
    {d : ℕ} (p : ColumnLoops V d)

/-- Move once to the section, then take the prescribed reverse loop for
each column. The resulting determinant has the original absolute value. -/
theorem named_design [Nonempty I] (h : Realizes a f p.path) (hp : P.Punctured) (x : P.Y) :
    ∃ u : PathDesign (tensorBell V a f δ p.v) x, u.name = id ∧
      u.mat.det.natAbs = p.M.det.natAbs := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨first⟩ := ShearRoutes.exists_design ((tensor_spans V a f δ p h).every hp x)
  let y := first.tip i₀
  have hy : y ∈ P.landing := first.lands i₀
  have way : JoinedIn (P.fiber (P.base x)) x y := ⟨first.path i₀, first.inside i₀⟩
  have same : P.base y = P.base x := way.target_mem
  choose z land join notes using tensor_column V a f δ p h y hy
  rw [same] at join
  choose path within using fun i => way.trans (join i)
  let g := V.shift (δ y hy)
  have cost := ArchSlice.Wire.ExcursionOrder.abs_det g p.M
  have det : (g.val * p.M).det ≠ 0 := by
    intro e
    exact p.det (Int.natAbs_eq_zero.mp (cost.symm.trans (by rw [e]; rfl)))
  exact ⟨⟨z, land, path, within, id, g.val * p.M, notes, det⟩, rfl, cost⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
