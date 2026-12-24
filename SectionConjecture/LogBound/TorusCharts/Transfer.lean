import SectionConjecture.LogBound.TorusCharts.Domain
import SectionConjecture.LogBound.TorusCharts.Slots
import SectionConjecture.LogBound.RationalRows.Centres
import SectionConjecture.LogBound.MarkedAgreement.Coefficients
import SectionConjecture.LogBound.MarkedAgreement.Matches

/-!
# Torus values and coefficients on one receiving sheet

Lemmas 12.2 and 17.1. Use the equation field chosen before the
multiple and the already recorded middle root of the representative.
-/

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower Packet.positive

open MarkedCentres MarkedTransfer
variable {A : MarkedJets.Preparation T z}

open Marking AffinePackets Fibres AffinePackets.Graph.Extensions
open RationalRows MarkedAgreement

variable {τ : Type} {V : Values l.T τ} (hv : V.Fits B) (F : V.Presentation u)
  {P : Packet r E D B W t i q} {a : P.Label}
  (C : Centre P a H) (L : ListBound H (F.slots ρ f.π.a)) (w : qbar →+* ℂ_[p])
  {ν : Fin (2 * f.π.a) → ℤ}

/-- Require the compositum in the existing field of coefficients. -/
def Contains (E : IntermediateField f.π.F ℂ_[p]) (K : IntermediateField ℚ k) : Prop :=
  ∀ x ∈ K, algebraMap k ℂ_[p] x ∈ E

/-- The new torus coordinates are evaluated at the very same
group point as the original scalar entries. -/
def target (hv : V.Fits B) (P : Packet r E D B W t i q)
    (j : P.point.C.sample.R.reps) : τ → ℂ_[p] :=
  V.atPoint (P.point.middle j).val (hv.unit _)

omit [CharZero k] in
/-- The graph at the receiving point is regular, and its solution
uses the actual endpoint values. -/
theorem target_solution (j : P.point.C.sample.R.reps) :
    let w := localEntries P u z j
    (F.slots ρ f.π.a).Defined w ∧ (F.slots ρ f.π.a).Solves w (target hv P j) := by
  let X := (D.evaluate (P.point.lifted.eval j) z).divide l.sectionAtZero (2 ^ r.level i)
    (P.point.middle j).val
  exact ⟨F.defined_slots X (hv.unit _), F.solves_slots X (hv.unit _)⟩

/-- All coefficients of the enlarged list agree on the given
reading. The receiver embedding on the whole algebraic closure
can vary. -/
theorem coefficients (hk : Contains E L.ground.field)
    (hw : w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a ν)
    (n R : ℕ) (j) :
    MvPolynomial.map (w.comp C.ext.toQ) (L.rows n R j) =
      MvPolynomial.map (algebraMap k ℂ_[p]) (L.rows n R j) := by
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
  apply C.on_ground w hw
  apply (show E ≤ Stages.fixedField f E from le_sup_left)
  exact hk _ (L.coefficients n R j m).1

end
end SectionConjecture.LogBound.TorusCharts
