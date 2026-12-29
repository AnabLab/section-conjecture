import SectionConjecture.LogBound.GeneratingLine.PointWindow
import SectionConjecture.LogBound.GeneratingLine.TupleMotion
import SectionConjecture.LogBound.SeedEstimates.SectionPorts

/-!
# The opening disk at an issued algebraic lift

Trmark 194–212 and 370–395. The row fixes the starting point in
the ordered chart. Both affine sections are read at the chosen mark
above this row, before taking a return or moving to a landing.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple

open OAI.AlgebraicGeometry.ZilberPink Transport Tangent Metric
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open RootedSweep MarkedCharts CircleSeed.GeometricTree.Ordinary

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : Polynomial E →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {F : IntermediateField ℚ ℂ} {O : VariationTuple}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c : TupleIndex O → F} {b : TupleIndex O → R}
    {s : Set E} {t : Set R} {Q : Formula c (tupleJet O F)}
    (d : OrderedTuple (p := p) (q := q) O σ hz w b s t Q)

set_option maxHeartbeats 400000 in
/-- At the original embedding the ordered disk is available for
every root order, with the specified desk arcs and the same row
underlying the point of the line. -/
theorem source_disk (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    {H : Hall} (u : SectionPorts H O) (h : H.A →+* E)
    (a m : ∀ j, (O.t j).ι → E) (incl : tupleCoeffs O a m ⊆ s)
    (line : ∀ j i, b ⟨j, some i⟩ =
      p (Polynomial.C (a j i) + Polynomial.X * Polynomial.C (m j i)))
    (base : ∀ j i, a j i = h ((u.face j).ψ ((O.B j).face.X i)))
    (slope : ∀ j i, m j i = h (u.slope j i))
    {κ : Type} [CommRing κ] (σ₀ : κ →+* ℂ) (row : d.base.B →+* κ)
    (ground : ∀ x : k, σ₀ (row (d.base.base (f (MvPolynomial.C x)))) = σ x)
    (y : H.Mark) (read : H.eval y = σ₀.comp (row.comp (d.base.base.comp h))) :
    letI : Algebra (Polynomial d.M.A.R) d.hall.A := d.M.D.param
    let χ := (σ₀.comp row).comp d.M.A.incl
    χ.comp d.M.D.ev = σ₀.comp (row.comp d.M.D.toSpread) ∧
    (χ.comp d.M.D.ev).comp (algebraMap d.hall.E d.hall.A) = algebraMap d.hall.E ℂ ∧
    ReadsTuple (J := d.hall) (withArcs O (u.arcs y)) d.u χ ∧
    ∃ (Z : Set (TupleIndex O → ℂ)) (r δ : ℝ), 0 < r ∧ 0 < δ ∧
      Nonempty (CuspLine.DiskLift (J := d.hall) d.M.D.ev d.M.line d.u χ Z δ) ∧
      ∀ e, Nonempty (TupleDisk (O := withArcs O (u.arcs y)) (J := d.hall)
        d.u d.legs.arm d.zero d.M.D.ev Z r δ e) := by
  let : Algebra (Polynomial d.M.A.R) d.hall.A := d.M.D.param
  obtain ⟨Z, x, ε, δ, r, he, hδ, hr, ref, _, win, arms⟩ :=
    d.window_at hc (σ₀.comp row) ground
  obtain ⟨_, fixed, lift⟩ := win 0 (mem_closedBall_self he.le)
  rw [ref] at fixed lift
  obtain ⟨a', m', aff, ha, hm⟩ := d.sections a m incl line
  have hb (j : O.J) (i : (O.t j).ι) :
      (σ₀.comp row) (d.M.A.incl (a' j i)) = (u.arcs y j).b i := by
    refine (congrArg (σ₀.comp row) (ha j i)).trans ?_
    rw [base, ← u.base_eval, read]
    rfl
  have hs (j : O.J) (i : (O.t j).ι) :
      (σ₀.comp row) (d.M.A.incl (m' j i)) = (u.arcs y j).slope i := by
    refine (congrArg (σ₀.comp row) (hm j i)).trans ?_
    rw [slope]
    exact RingHom.congr_fun read.symm (u.slope j i)
  exact ⟨rfl, fixed, ⟨a', m', aff, hb, hs⟩, Z, r, δ, hr, hδ, lift, arms (u.arcs y)⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple
