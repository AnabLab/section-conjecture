import SectionConjecture.LogBound.MarkedAgreement.Actual
import SectionConjecture.LogBound.MarkedAgreement.Matches
import SectionConjecture.LogBound.MarkedAgreement.Coefficients
import SectionConjecture.LogBound.MarkedAgreement.Taylor

/-!
# The same marked point at every receiver

Proposition 12.1 and Lemma 12.2. Keep the alternatives, the
coefficient field, and both ordinary and local Taylor data together.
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

include hi hg hw in
omit [IsAlgClosed k] in
/-- A single representative realizes the original tuple, basis,
two division identities and full scalar tuple simultaneously.
The same ordinary centre works for all offsets. -/
theorem Plan.record :
    ∃ j, Actual P a ν w j ∧
      (w.comp C.ext.toQ) ∘ MarkedJets.entries C.g (r.level i) = localEntries P u z j :=
  (reading (P := P) (a := a) (ν := ν) w hw).elim fun j hj =>
    ⟨j, hj, Exists.elim hj fun φ hφ => hφ.elim fun _ h =>
      X.entry_eq C w hi hg hw j φ h.1 h.2.2.1 h.2.2.2.2.2⟩

include hi hg hw in
omit [IsAlgClosed k] in
/-- The ordinary scalar list, its integral equations, and its Taylor
matrices at every order have their prescribed receiver values. The
representative still carries the basis and both division identities. -/
theorem Plan.data :
    ∃ j, Actual P a ν w j ∧
      (w.comp C.ext.toQ) ∘ MarkedJets.entries C.g (r.level i) = localEntries P u z j ∧
      ∀ R : ℕ,
        (∀ b : Labels H R, MvPolynomial.aeval (localEntries P u z j)
          (H.list.rows (r.level i) R b) = 0) ∧
        ∀ d : ℕ, (matrix d (algebraMap k k) (MarkedJets.entries C.g (r.level i))
          (H.list.rows (r.level i) R)).map (w.comp C.ext.toQ) =
            matrix d (algebraMap k ℂ_[p]) (localEntries P u z j) (H.list.rows (r.level i) R) := by
  refine (X.record C w hi hg hw).elim fun j h => ⟨j, h.1, h.2, fun R => ?_⟩
  have he := h.2
  have hc := X.equations C w hi hw (r.level i) R
  exact ⟨zero_eq _ _ _ _ _ hc he rfl (MarkedJets.vanish C.g _ R),
    taylor_eq _ _ _ _ _ hc he⟩

end
end SectionConjecture.LogBound.MarkedAgreement
