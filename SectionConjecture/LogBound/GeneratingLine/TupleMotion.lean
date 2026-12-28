import SectionConjecture.LogBound.GeneratingLine.OrderedTuple
import SectionConjecture.LogBound.GeneratingLine.MotionArms
import SectionConjecture.LogBound.SeedEstimates.TupleMatched

/-!
# Read every affine section at the given displacement

Trwindow 92–116 and trmark 155–220. The motion on the original
spread is shared between the various ordered covers. The coefficients
of a repeated occurrence are still read separately, at the same point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open RootedSweep MarkedCharts Polynomial Metric

variable {O : VariationTuple} {E : Type}

/-- The finite set to ask for when descending the ordered chart. -/
def tupleCoeffs (O : VariationTuple) (a m : ∀ j, (O.t j).ι → E) : Set E :=
  Set.range (Sigma.uncurry a) ∪ Set.range (Sigma.uncurry m)

theorem tupleCoeffs_finite (a m : ∀ j, (O.t j).ι → E) : (tupleCoeffs O a m).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

namespace OrderedTuple

variable {k R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {F : IntermediateField ℚ ℂ}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c : TupleIndex O → F} {b : TupleIndex O → R}
    {s : Set E} {t : Set R} {v : TupleIndex O → F} {Q : Formula c v}
    (d : OrderedTuple (p := p) (q := q) O σ hz w b s t Q)

private theorem affine_at (i : TupleIndex O) {a m : E}
    (line : b i = p (C a + X * C m))
    {a' m' : d.M.A.R} (ha : d.M.A.incl a' = d.base.base a)
    (hm : d.M.A.incl m' = d.base.base m) :
    d.u i = algebraMap d.M.A.R[X] d.M.D.R (C a' + X * C m') := by
  apply d.M.D.inj
  refine (d.lifts i).trans ?_
  refine (congrArg (d.base.incl.comp (d.order.incl.comp d.incl)) line).trans ?_
  refine (RingHom.congr_fun d.base.moved (C a + X * C m)).trans ?_
  refine Eq.trans ?_ (d.M.D.comm (C a' + X * C m')).symm
  apply congrArg d.base.param
  simp only [coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, ha, hm]

variable (a m : ∀ j, (O.t j).ι → E)

/-- Lift the coefficients once. The same array works for every
evaluation of the horizontal base on the ordered cover. -/
theorem sections (incl : tupleCoeffs O a m ⊆ s)
    (line : ∀ j i, b ⟨j, some i⟩ = p (C (a j i) + X * C (m j i))) :
    ∃ a' m' : ∀ j, (O.t j).ι → d.M.A.R,
      (∀ j i, d.u ⟨j, some i⟩ = algebraMap d.M.A.R[X] d.M.D.R
        (C (a' j i) + X * C (m' j i))) ∧
      (∀ j i, d.M.A.incl (a' j i) = d.base.base (a j i)) ∧
      (∀ j i, d.M.A.incl (m' j i) = d.base.base (m j i)) := by
  choose a' ha using fun j i => d.extra (a j i)
    (incl (Or.inl ⟨⟨j, i⟩, rfl⟩))
  choose m' hm using fun j i => d.extra (m j i)
    (incl (Or.inr ⟨⟨j, i⟩, rfl⟩))
  exact ⟨a', m', fun j i => d.affine_at _ (line j i) (ha j i) (hm j i), ha, hm⟩

/-- Read an arbitrary mark and slope with the given coordinates.
The displacement must fit in the original and the ordered disks. -/
theorem reads [Algebra.IsAlgebraic ℚ k] (incl : tupleCoeffs O a m ⊆ s)
    (line : ∀ j i, b ⟨j, some i⟩ = p (C (a j i) + X * C (m j i)))
    (hf : f.Etale)
    (χ : (Fin g → ℂ) → d.M.A.R →+* ℂ) {ε : ℝ}
    (anchor : χ 0 = d.base.point.comp d.M.A.incl)
    (cont : ∀ b, ContinuousOn (fun t => χ t b) (closedBall 0 ε))
    (coords : ∀ t ∈ closedBall 0 ε, ∀ j,
      χ t (d.M.A.chart (MvPolynomial.X j)) = z (f (MvPolynomial.X j)) + t j)
    (u : (Fin g → ℂ) → E →+* ℂ) {η : ℝ}
    (ref : u 0 = z)
    (move : ∀ t ∈ closedBall 0 η, ∀ j, u t (f (MvPolynomial.X j)) = z (f (MvPolynomial.X j)) + t j)
    (cu : ∀ b, ContinuousOn (fun t => u t b) (closedBall 0 η))
    (v₀ : Fin g → ℂ) (hχ : v₀ ∈ closedBall 0 ε) (hu : v₀ ∈ closedBall 0 η)
    (α : ∀ j, Arc (O.B j)) (base : ∀ j i, u v₀ (a j i) = (α j).b i)
    (slope : ∀ j i, u v₀ (m j i) = (α j).slope i) :
    letI : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
    ReadsTuple (J := d.hall) (R := d.M.A.R) (withArcs O α) d.u (χ v₀) := by
  let : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
  let S := closedBall (0 : Fin g → ℂ) (min ε η)
  have hS : v₀ ∈ S := mem_closedBall.mpr (le_min (mem_closedBall.mp hχ) (mem_closedBall.mp hu))
  have start : (0 : Fin g → ℂ) ∈ S :=
    mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hS))
  have sub : S ⊆ closedBall 0 η := closedBall_subset_closedBall (min_le_right ..)
  let : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall _ _).isPreconnected
  have sub' : S ⊆ closedBall 0 ε := closedBall_subset_closedBall (min_le_left ..)
  have cq (r) : Continuous fun t : S => χ t.val r :=
    continuousOn_iff_continuous_domRestrict.mp ((cont r).mono sub')
  let origin : S := ⟨0, start⟩
  let stop : S := ⟨v₀, hS⟩
  obtain ⟨x, initial, eval, field, cx, _⟩ := d.M.A.extend_family
    (fun t : S => χ t.val) cq origin d.base.point anchor.symm
  have coord (t : S) (j : Fin g) :
      x t (d.base.base (f (MvPolynomial.X j))) = u t.val (f (MvPolynomial.X j)) := by
    have e := RingHom.congr_fun (eval t) (d.M.A.chart (MvPolynomial.X j))
    rw [RingHom.comp_apply, d.M.A.coord, RingHom.comp_apply] at e
    exact e.trans ((coords _ (sub' t.property) j).trans (move _ (sub t.property) j).symm)
  have cu' (r) : Continuous fun t : S => u t.val r :=
    continuousOn_iff_continuous_domRestrict.mp ((cu r).mono sub)
  have same := d.base.continued hf x (fun t : S => u t.val) origin initial ref cx cu'
    (fun t i => by
      have cst := constant_field (fun v : S => (u v.val).comp (f.comp MvPolynomial.C))
        (fun a => cu' (f (MvPolynomial.C a))) t origin
      exact (field t i).trans ((RingHom.congr_fun d.base.lies _).trans
        ((RingHom.congr_fun ref.symm _).trans (RingHom.congr_fun cst.symm i)))) coord
  have read {r r'} (eq : d.M.A.incl r' = d.base.base r) : χ v₀ r' = u v₀ r :=
    (RingHom.congr_fun (eval stop).symm r').trans
      ((congrArg (x stop) eq).trans (RingHom.congr_fun (same stop) r))
  obtain ⟨a', m', aff, ha, hm⟩ := d.sections a m incl line
  exact ⟨a', m', aff, fun j i => (read (ha j i)).trans (base j i),
    fun j i => (read (hm j i)).trans (slope j i)⟩

end OrderedTuple

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
