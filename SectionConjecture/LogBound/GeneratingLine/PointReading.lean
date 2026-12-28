import SectionConjecture.LogBound.GeneratingLine.TupleMotion

/-!
# The common motion at the chosen lift

Trmark 155–220. Work over the final spread, with one motion for all
ordered tuples. The point over the torsion centre can differ from the
generic anchor used to order the tuple.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open RootedSweep MarkedCharts Polynomial Metric

variable {O : VariationTuple} {E : Type}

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

variable (a m : ∀ j, (O.t j).ι → E)

/-- Compare the whole ordered chart on the common closed ball,
then read the affine sections of the actual tuple. -/
theorem reads_over (incl : tupleCoeffs O a m ⊆ s)
    (line : ∀ j i, b ⟨j, some i⟩ = p (C (a j i) + X * C (m j i)))
    (χ : (Fin g → ℂ) → d.M.A.R →+* ℂ) {ε : ℝ}
    (u : (Fin g → ℂ) → d.base.B →+* ℂ) {η : ℝ}
    (start : χ 0 = (u 0).comp d.M.A.incl)
    (cont : ∀ b, ContinuousOn (fun t => χ t b) (closedBall 0 ε))
    (cu : ∀ b, ContinuousOn (fun t => u t b) (closedBall 0 η))
    (coord : ∀ t ∈ closedBall 0 ε, t ∈ closedBall 0 η → ∀ j,
      χ t (d.M.A.chart (MvPolynomial.X j)) = u t (d.base.base (f (MvPolynomial.X j))))
    (v₀ : Fin g → ℂ) (hχ : v₀ ∈ closedBall 0 ε) (hu : v₀ ∈ closedBall 0 η) :
    letI : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
    χ v₀ = (u v₀).comp d.M.A.incl ∧
      ∀ (α : ∀ j, Arc (O.B j)),
        (∀ j i, u v₀ (d.base.base (a j i)) = (α j).b i) →
        (∀ j i, u v₀ (d.base.base (m j i)) = (α j).slope i) →
        ReadsTuple (J := d.hall) (R := d.M.A.R) (withArcs O α) d.u (χ v₀) := by
  let : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
  let S := closedBall (0 : Fin g → ℂ) (min ε η)
  have hS : v₀ ∈ S := mem_closedBall.mpr (le_min (mem_closedBall.mp hχ) (mem_closedBall.mp hu))
  have origin : (0 : Fin g → ℂ) ∈ S :=
    mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hS))
  have sε : S ⊆ closedBall 0 ε := closedBall_subset_closedBall (min_le_left ..)
  have sη : S ⊆ closedBall 0 η := closedBall_subset_closedBall (min_le_right ..)
  let : Algebra (MvPolynomial (Fin g) ℚ) d.M.A.R := d.M.A.chart.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin g) ℚ) d.M.A.R :=
    RingHom.etale_algebraMap.mp d.M.A.etale
  have same : Set.EqOn χ (fun t => (u t).comp d.M.A.incl) S :=
    TraceCharts.EtaleLift.eqOn_of_isPreconnected (P := MvPolynomial (Fin g) ℚ)
      (convex_closedBall _ _).isPreconnected (fun r => (cont r).mono sε)
      (fun r => (cu (d.M.A.incl r)).mono sη)
      (fun y hy x => by
        have e : (χ y).comp d.M.A.chart = ((u y).comp d.M.A.incl).comp d.M.A.chart :=
          MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_rat
            ((χ y).comp (d.M.A.chart.comp MvPolynomial.C))
            (((u y).comp d.M.A.incl).comp (d.M.A.chart.comp MvPolynomial.C))) r)
            (fun j => (coord y (sε hy) (sη hy) j).trans
              (congrArg (u y) (d.M.A.coord j)).symm)
        exact RingHom.congr_fun e x)
      origin start
  have at₀ : χ v₀ = (u v₀).comp d.M.A.incl := same hS
  refine ⟨at₀, fun α base slope => ?_⟩
  have read {r r'} (eq : d.M.A.incl r' = d.base.base r) : χ v₀ r' = u v₀ (d.base.base r) :=
    (RingHom.congr_fun at₀ r').trans (congrArg (u v₀) eq)
  obtain ⟨a', m', aff, ha, hm⟩ := d.sections a m incl line
  exact ⟨a', m', aff, fun j i => (read (ha j i)).trans (base j i),
    fun j i => (read (hm j i)).trans (slope j i)⟩

end OrderedTuple

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
