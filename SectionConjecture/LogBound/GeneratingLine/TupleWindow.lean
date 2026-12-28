import SectionConjecture.LogBound.GeneratingLine.OrderedTuple
import SectionConjecture.LogBound.SeedEstimates.TupleDisk

/-!
# One window on the ordered tuple

Trmark 155–220. The puncture calculation on each fibre supplies
both the denominator condition and the converse needed when lifting
a loop. The window uses the chart coordinates of the original base.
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

theorem line (hc : algebraMap F ℂ ∘ c = tupleCenter O) :
    TupleLine (O := O) (J := d.hall) (F := F) (c := c) d.M.line Q d.u d.legs.arm :=
  ⟨hc, d.aux, d.legs.reads, fun x =>
    ((d.legs.domain _ _).mp ((show Cage d.hall from d.M.line).pt_clear x)).2.1⟩

theorem liftable (r : d.hall.Pt) (w : ℂ) (hw : w ≠ 0)
    (hd : aeval w Q.D ≠ 0)
    (good : ∀ j, Q.atPoint (r ∘ d.u) w ∘ (Sigma.mk j : _ → TupleIndex O) ∈
      (O.B j).open.good) : ∀ i ∈ d.M.line.holes, w ≠ r i :=
  (d.legs.domain r w).mpr ⟨hw, hd, good⟩

theorem on_face (r : d.hall.Pt) (j : O.J) :
    (fun i => r (d.u ⟨j, some i⟩)) ∈ (O.B j).face.good := by
  have co : (O.B j).face.coord ((d.legs.base j).pt r) = fun i => r (d.u ⟨j, some i⟩) :=
    funext fun i => congrArg r (d.legs.base_eq j i)
  exact co ▸ (O.B j).face.good_coord _

local notation "pt₀" => d.base.point.comp d.M.A.incl

/-- Neither a displacement nor any arc or root order enters the
choice of the chart and its three radii. -/
theorem window (hc : algebraMap F ℂ ∘ c = tupleCenter O) :
    letI : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
    ∃ (K : Set (TupleIndex O → ℂ)) (x : (Fin g → ℂ) → d.M.A.R →+* ℂ) (ε δ r : ℝ),
      0 < ε ∧ 0 < δ ∧ 0 < r ∧ x 0 = pt₀ ∧
      (∀ a, ContinuousOn (fun z => x z a) (Metric.closedBall 0 ε)) ∧
      (∀ u ∈ Metric.closedBall 0 ε,
        (∀ i, x u (d.M.A.chart (MvPolynomial.X i)) = z (f (MvPolynomial.X i)) + u i) ∧
        ((x u).comp d.M.D.ev).comp (algebraMap d.hall.E d.hall.A) = algebraMap d.hall.E ℂ ∧
        Nonempty (CuspLine.DiskLift (J := d.hall) d.M.D.ev d.M.line d.u (x u) K δ)) ∧
      ∀ a : ∀ j, Arc (O.B j), ∀ e,
        Nonempty (TupleDisk (O := withArcs O a) (J := d.hall)
          d.u d.legs.arm d.zero d.M.D.ev K r δ e) := by
  let : Algebra d.M.A.R[X] d.hall.A := d.M.D.param
  let : Algebra.Etale d.M.A.R[X] d.hall.A := d.M.D.etale
  have fixed : ((pt₀).comp d.M.D.ev).comp (algebraMap d.hall.E d.hall.A) =
      algebraMap d.hall.E ℂ :=
    RingHom.ext d.hall.a.commutes
  obtain ⟨K, x, ε, δ, r, he, hδ, hr, ref, cont, read, arms⟩ :=
    tuple_anchor (O := O) (F := F) (c := c) (J := d.hall)
      (d.line hc) d.field d.zero_axis d.on_face d.zero
      d.M.D.zero (pt₀) fixed d.M.A.chart d.M.A.etale
  refine ⟨K, x, ε, δ, r, he, hδ, hr, ref, cont, fun u hu => ?_, arms⟩
  obtain ⟨coords, fixed, lift⟩ := read u hu
  refine ⟨fun i => ?_, fixed, lift⟩
  rw [coords, RingHom.comp_apply, d.M.A.coord]
  exact congrArg (· + u i) (RingHom.congr_fun d.base.lies (f (MvPolynomial.X i)))

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedTuple
