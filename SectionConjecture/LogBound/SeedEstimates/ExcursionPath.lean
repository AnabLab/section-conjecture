import SectionConjecture.LogBound.SeedEstimates.ReferenceMargins
import SectionConjecture.LogBound.SeedEstimates.ExcursionBasis
import SectionConjecture.LogBound.SeedEstimates.ReferenceNotes

/-!
# Vertical paths from reference excursions on the issued wire

Trmark 164–186 and trcal 238–246, 289–312. Use the reference charts
of `reference_bounds` and the auxiliary samples of the horizontal
visits. The reference origin and the horizontal sample may be in
different Betti markings. No short steps, determinant estimate in
the sampled basis or product comparison on the wire are assumed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates MovingGates.Vertical
open Matrix Real
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} {u : Letters w} {wet : w.Wet} {x : Circle} {D : ℕ}

/-- The fixed reference design and its identification on one horizontal
fibre. The order and row permutation belong to the original wire. -/
structure Excursion (u : Letters w) (wet : w.Wet) (x : Circle) (D : ℕ) where
  T : Type
  [top : TopologicalSpace T]
  P : MarkedLines T
  B : MarkedBlock P b.n
  Z : Type
  c : ShearRoutes B.gen Z
  f : Z → ℂ
  y : P.Y
  sings : c.Sings f y
  cost : c.mat.det.natAbs ≤ D
  r : ℝ
  margin : Margin w.S (foot wet x) r
  depth : 4 * exp (-ℓ.S false) ≤ r
  origin : P.z y = foot wet x w.S.c + 1
  order : ExcursionOrder (fun i => (c.line i).n) w.r.n
  centres (j) : j ≠ 0 → j ≠ Fin.last w.r.n →
    foot wet x (w.r.centre j) = order.coord (P.z y) (P.aux (P.base y)) f j
  skip (j) : j ∉ Set.range order.pos → u.row j.succ = 1
  s : HyperbolicMarking P (P.base y)
  m : MarkedLine w.M s.p b
  base : m.base = foot wet x
  τ : Equiv.Perm b.X
  rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B)
  action (g) : u.main g = τ⁻¹ * m.action g * τ
  samples : u.Samples wet x m τ order.pos (fun i z => B.gen.note (c.name i) (s.loft.mark z))

attribute [instance] Excursion.top

theorem Excursion.steps (a : u.Excursion wet x D) (first : u.row 0 = 1)
    (zero : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0) :
    ∃ (A : Matrix b.n b.n ℤ) (τ : Equiv.Perm b.X), A.det ≠ 0 ∧ A.det.natAbs ≤ D ∧
      ∃ F : Patches w.M (foot wet x),
        Crossing F (foot wet x w.S.c) u.main (placedIdeal b A τ false) u.row (lift wet x 1) := by
  obtain ⟨v, g, loop, center, coords, short, notes⟩ := a.order.at_mark a.s rfl a.sings
  have det := ExcursionOrder.abs_det g a.c.mat
  have last : u.row (Fin.last w.r.n) = 1 := by
    have hn : 0 < w.r.n := lt_of_lt_of_le (by decide : 0 < 2) a.order.long
    let j : Fin w.r.n := ⟨w.r.n - 1, by omega⟩
    have hj : j.succ = Fin.last w.r.n := Fin.ext (Nat.sub_add_cancel hn)
    rw [← hj]
    apply a.skip
    rintro ⟨i, e⟩
    exact a.order.inside i ((congrArg Fin.succ e).trans hj)
  have read (i : b.n) : Reads a.m u.main a.τ (v (a.order.pos i).succ)
      (lift wet x 1 (a.order.pos i).succ) (u.row (a.order.pos i).succ) i
        ((g.val * a.c.mat).col i) := by
    obtain ⟨z, hz, row⟩ := a.samples i
    rw [← (notes i).2]
    exact Reads.of_sample a.s a.B a.m u.main a.τ a.rep a.action i (a.c.name i)
      (notes i).1 hz row
  have h := crossing a.m u.main a.τ (foot wet x w.S.c) v (lift wet x 1) u.row
    a.order.pos (g.val * a.c.mat) a.order.long loop (center.trans a.origin) short
    (fun j => (lift_base wet x 1 j).trans a.base.symm)
    (fun j h k => (lift_centre wet x j (zero j h k)).trans
      ((a.centres j h k).trans (coords j).symm))
    first last a.order.inside a.skip read
  rw [a.base] at h
  refine ⟨_, a.τ, ?_, det.le.trans a.cost, h⟩
  exact fun eq => a.c.det (Int.natAbs_eq_zero.mp (det.symm.trans (by rw [eq]; rfl)))

/-- The vertical input of the paid comparison. Movement at the first and
last vertices comes from the same formal marking. The radius and the
determinant bound may be fixed before any finite markings are issued. -/
theorem Path.of_excursions (start : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (middle : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n → w.r.arc j = 0)
    (closed : (w.γ (Fin.last w.r.n)).1 = (w.γ 0).1) (first : u.row 0 = 1)
    (charts : ∀ x, Nonempty (u.Excursion wet x D)) : u.Path wet D := by
  have h (x) : Margin w.S (foot wet x) (4 * exp (-ℓ.S false)) := by
    obtain ⟨a⟩ := charts x
    exact a.margin.mono a.depth
  refine ⟨start, arc, middle, closed, (h 1).1, fun x j hj => ((h x).2 j hj).1,
    fun x j hj => ((h x).2 j hj).2, fun x => ?_⟩
  obtain ⟨a⟩ := charts x
  exact a.steps first middle

end

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters
