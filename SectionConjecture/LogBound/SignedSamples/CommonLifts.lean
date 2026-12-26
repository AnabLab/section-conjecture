import SectionConjecture.LogBound.PeriodBoxes.TraceBasis
import SectionConjecture.LogBound.SignedSamples.Covered

/-!
# The common lifts of the actual packet labels

Use the common trace chart for the chosen working box. The accepted label determines
one lift at the restricted embedding, which is then translated by each perturbation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SignedSamples

open SAV IntermediateField Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision Counterexample.Coordinates.Prepared
open MarkedDraws Vertical AGp.Mark PeriodBoxes Trace TraceRows

attribute [local instance] Counterexample.Coordinates.completedAlgebra
attribute [local instance] Packet.ground Packet.tower Packet.positive

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}
  [Algebra f.π.F ℂ] {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀) (P : Packet r E D B W t i w.q)

set_option maxHeartbeats 400000 in
/-- The selected division point plus the displacement in the fixed group chart.
The division point is independent of the inner angles. -/
noncomputable def displaced {I : Type} (d : Divisors f.π.A f.π.a I)
    (a : P.point.C.sample.s.L →ₐ[f.π.F] ℂ) (z : P.Label) (δ : Space f.π.a) :
    (model f.π.A).pt (base f.π.F ℂ) :=
  points f.π.A ℂ (f.π.A.map a
    (P.point.Z.points.divisionList P.point.C.sample.s P.readings.shift z)) +
    (model f.π.A).exp (base f.π.F ℂ) (d.u (d.κ δ))

set_option maxHeartbeats 400000 in
/-- The first endpoint condition of `fibre_of_gates` for the actual packet. The compact working
region is fixed by the divisors and the working box, and the lift at an accepted label is chosen
before the perturbation. Every translate has the prescribed group point.
See Lemma 22.4, addendum Proposition 42 and trmean 190–237. -/
theorem exists_common_lifts {I : Type} [Fintype I] (d : Divisors f.π.A f.π.a I)
    (hU₀ : U₀ ⊆ TraceRows.good d.M) (a : P.point.C.sample.s.L →ₐ[f.π.F] ℂ) :
    let region := (d.sections w.c).region
    ∃ v : P.Label → Space f.π.a,
      ∀ z : P.Label,
        accepted (W := U₀) P.point.Z.points P.point.C.sample.s P.readings.shift z a.toRingHom →
        (v z ∈ region.D ∧ TraceRows.project region.B (v z) =
          w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift a z) ∧
        ∀ δ, w.c.point (TraceRows.project region.B (v z + region.κ δ)) =
          displaced w P d a z δ := by
  exact @Divisors.records _ _ _ _ _ _ d w.c _ _ _ _ _ _ _ P.point.T _
    (r.affineGraph E i) _ P.point.Z.B P.point.Z.points P.point.C.sample.s
    P.ground P.tower P.readings.shift a U₀ hU₀

end SectionConjecture.LogBound.SignedSamples
