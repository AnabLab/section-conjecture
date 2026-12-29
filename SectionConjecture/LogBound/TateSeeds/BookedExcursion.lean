import SectionConjecture.LogBound.TateSeeds.TateSeat
import SectionConjecture.LogBound.SeedEstimates.ExcursionBasis

/-!
# One lifted excursion for the two scalar readings

Trcal 194–216, 236–258. Lift the prescribed excursion on the measured
line. Keep its very same lifts and names for the ordered visit and the
determinant comparison on the reference loop.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open HodgeBounds SurfaceMetric Transport PeriodCalibration MarkedCharts
open Presentation Circuit Arena MumfordTate.Spec VolumeComparison AnnularComparison
open DiagramBounds FourierGates Adapter Puiseux MovingGates Matrix
open ArchSlice.Wire ArchSlice.Wire.Letters MovingGates.Vertical
open BoundaryCosts.Physical ShearCalibration
open scoped Grid Alphabet UpperHalfPlane Classical

variable {b : TensorBand} {w : CuspRoute Unit}
    {σ : qbar →+* ℂ} {Q : Pool} {S : Bool → ℝ}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {t : T}
    {B : MarkedBlock P b.n} {Z : Type} {θ : Circle}
    {s : HyperbolicMarking P t} {τ : Equiv.Perm b.X} {D d : ℕ}

/-- The chart, measured lift and column names are prescribed. Use the
same ordered lifts in the visit and in the reference, including returns
to the auxiliary point. The reference matrix keeps the full determinant
bound under a common change of integral basis. -/
theorem booked_excursion (r : Rows b w)
    (wet : ∀ (θ : Circle) j f, Absolute σ (Q.tint S (pair 1 θ) ∘ cuspSlot) (w.fibre j f))
    (E : ArchChart B) (m : MarkedLine w.M s.p b)
    (rep : m.action.comp m.δ = (PeriodCalibration.labels b).comp (s.mon B))
    (action : ∀ g, r.main g = τ⁻¹ * m.action g * τ)
    (count : w.C = m.C) (initial : m.β s.start = markedAt wet θ 0)
    (base : m.base = σ.comp w.M.q)
    (c : ShearRoutes B.gen Z) (f : Z → ℂ) (x : P.Y)
    (fibre : P.base x = t) (sings : c.Sings f x)
    (start : P.z x = σ (w.M.q w.S.c) + 1)
    (o : ExcursionOrder (fun i => (c.line i).n) w.r.n)
    (pos : o.pos = r.pos)
    (centres : ∀ j, j ≠ 0 → j ≠ Fin.last w.r.n →
      σ (w.M.q (w.r.centre j)) = o.coord (P.z x) (P.aux (P.base x)) f j)
    (size : c.mat.det.natAbs ≤ D) (rows : Reduces b.n D d)
    (tips : ∀ i z, s.loft.mark z ∈ P.landing →
      Reads m r.main τ z (markedAt wet 1 (r.pos i).succ)
        (r.row (r.pos i).succ) i (B.gen.note (c.name i) (s.loft.mark z))) :
    ∃ v : Visit r wet E s τ θ, v.name = c.name ∧ v.m = m ∧
      ∃ ref : Reference r wet d, ref.τ = τ ∧ ref.y = v.y ∧
        ref.A.det.natAbs = c.mat.det.natAbs := by
  obtain ⟨y, g, back, origin, coord, short, notes⟩ := o.at_mark s fibre sings
  rw [pos] at notes
  have points (j : Fin (w.r.n + 1)) (hj : j ≠ 0) (hl : j ≠ Fin.last w.r.n) :
      σ (w.M.q (w.r.centre j)) = (s.p (y j)).val :=
    (centres j hj hl).trans (coord j).symm
  let v : Visit r wet E s τ θ :=
    ⟨m, rep, action, count, initial, y, points, c.name, fun i => (notes i).1,
      fun i => tips i _ (notes i).1⟩
  have det := ExcursionOrder.abs_det g c.mat
  have nz : (g.val * c.mat).det ≠ 0 :=
    fun eq => c.det (Int.natAbs_eq_zero.mp (det.symm.trans (by rw [eq]; rfl)))
  refine ⟨v, rfl, rfl, ⟨g.val * c.mat, τ, nz, D, det.le.trans size, rows, P.U t, s.p, m,
    base, y, back, origin.trans start, short, points, ?_⟩, rfl, rfl, det⟩
  intro i
  rw [← (notes i).2]
  exact tips i _ (notes i).1

end SectionConjecture.LogBound.SeedEstimates.CuspRoute
end
