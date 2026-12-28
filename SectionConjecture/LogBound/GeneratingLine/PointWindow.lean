import SectionConjecture.LogBound.GeneratingLine.TupleWindow

/-!
# A window at a specified point of the ordered spread

Trmark 155–220. Use the chosen lift over the torsion centre, keeping
the original ordered line, marked systems, and coefficient field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open RootedSweep MarkedCharts Polynomial

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {F : IntermediateField ℚ ℂ} {O : VariationTuple}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c : TupleIndex O → F} {b : TupleIndex O → R}
    {s : Set E} {t : Set R} {Q : Formula c (tupleJet O F)}
    (d : OrderedTuple (p := p) (q := q) O σ hz w b s t Q)

/-- The lift fixes the chart and all three radii before the arcs and
root order are chosen. Its coordinates are measured from that lift. -/
theorem window_at (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    (pt : d.base.B →+* ℂ)
    (hpt : ∀ x : k, pt (d.base.base (f (MvPolynomial.C x))) = σ x) :
    letI : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
    ∃ (K : Set (TupleIndex O → ℂ)) (x : (Fin g → ℂ) → d.M.A.R →+* ℂ) (ε δ r : ℝ),
      0 < ε ∧ 0 < δ ∧ 0 < r ∧ x 0 = pt.comp d.M.A.incl ∧
      (∀ a, ContinuousOn (fun z => x z a) (Metric.closedBall 0 ε)) ∧
      (∀ u ∈ Metric.closedBall 0 ε,
        (∀ i, x u (d.M.A.chart (MvPolynomial.X i)) =
          pt (d.base.base (f (MvPolynomial.X i))) + u i) ∧
        ((x u).comp d.M.D.ev).comp (algebraMap d.hall.E d.hall.A) = algebraMap d.hall.E ℂ ∧
        Nonempty (CuspLine.DiskLift (J := d.hall) d.M.D.ev d.M.line d.u (x u) K δ)) ∧
      ∀ a : ∀ j, Arc (O.B j), ∀ e,
        Nonempty (TupleDisk (O := withArcs O a) (J := d.hall)
          d.u d.legs.arm d.zero d.M.D.ev K r δ e) := by
  let : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
  let : Algebra.Etale d.M.A.R[X] d.hall.A := d.M.D.etale
  have fixed : ((pt.comp d.M.A.incl).comp d.M.D.ev).comp (algebraMap d.hall.E d.hall.A) =
      algebraMap d.hall.E ℂ :=
    RingHom.ext (d.M.D.orderedHall σ pt hpt).a.commutes
  obtain ⟨K, x, ε, δ, r, he, hδ, hr, ref, cont, read, arms⟩ :=
    tuple_anchor (O := O) (F := F) (c := c) (J := d.hall)
      (d.line hc) d.field d.zero_axis d.on_face d.zero
      d.M.D.zero (pt.comp d.M.A.incl) fixed d.M.A.chart d.M.A.etale
  refine ⟨K, x, ε, δ, r, he, hδ, hr, ref, cont, fun u hu => ?_, arms⟩
  obtain ⟨coords, fixed, lift⟩ := read u hu
  refine ⟨fun i => ?_, fixed, lift⟩
  rw [coords, RingHom.comp_apply, d.M.A.coord, RingHom.comp_apply]

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple
