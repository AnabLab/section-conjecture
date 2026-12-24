import SectionConjecture.LogBound.MarkedAgreement.Plan

/-!
# All equation coefficients at the sampled receiver

Section 12, equation (12.5). The preliminary ground field fixes the entire integral equation list.
-/

namespace SectionConjecture.LogBound.MarkedAgreement

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres MarkedTransfer
variable {A : MarkedJets.Preparation T z} {H : D.ListOnOpen z A.rate A.field A.exponent}

open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
variable (X : Plan s c A) {P : Packet r E D B W t i q} {a : P.Label}
  (C : Centre P a H) (w : qbar →+* ℂ_[p]) {ν : Fin (2 * f.π.a) → ℤ}
  (hi : X.Included E) (hg : W ⊆ X.guard D)
  (hw : w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a ν)

/-- The same finite type of row labels works at every dyadic depth. -/
abbrev Labels (H : D.ListOnOpen z α K e) (R : ℕ) :=
  Equations.Jet.Labels (Slots σ ρ f.π.a) (Fin T.chart.count ⊕ ↥(H.system.freeᶜ)) R

omit [IsAlgClosed k] in
/-- Finiteness for the height tests, independent of the stage. -/
theorem labels_finite [Finite σ] [Finite ρ] (H : D.ListOnOpen z α K e) (R : ℕ) :
    Finite (Labels H R) := T.finite H.system R

include hi hw in
omit [IsAlgClosed k] in
/-- The entire equation list goes to the prescribed integral
list of polynomials, at every cutoff and every division level. -/
theorem Plan.equations (n R : ℕ) (j : Labels H R) :
    MvPolynomial.map (w.comp C.ext.toQ) (H.list.rows n R j) =
      MvPolynomial.map (algebraMap k ℂ_[p]) (H.list.rows n R j) := by
  ext d
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  apply C.on_ground w hw
  apply (show E ≤ Stages.fixedField f E from le_sup_left)
  apply hi.2
  exact H.ground.le (H.list.coefficients n R j d).1

end
end SectionConjecture.LogBound.MarkedAgreement
