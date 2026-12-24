import SectionConjecture.LogBound.TorusCharts.Marked
import SectionConjecture.LogBound.TorusCharts.Transfer
import SectionConjecture.LogBound.TorusCharts.Agreement

/-!
# Simultaneous receiver identity in every coordinate

Lemmas 12.2 and 17.1. Start from any marked representative
already used for the division and for the short digits. It also
works for the added torus entries and every Taylor matrix.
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

variable [Finite τ] [Finite σ] [Finite ρ]

/-- All added coordinates and all Taylor identities use the
original embedding and the original representative j, without
any second choice of a point. -/
theorem same (hk : Contains E L.ground.field)
    (hw : w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a ν)
    (j : P.point.C.sample.R.reps)
    (hx : (w.comp C.ext.toQ) ∘ MarkedJets.entries C.g (r.level i) =
      localEntries P u z j) :
    let ψ := w.comp C.ext.toQ
    let X := TorusCharts.entries hv C.g (r.level i)
    let Z := Sum.elim (localEntries P u z j) (target hv P j)
    ψ ∘ X = Z ∧
    ∀ R : ℕ,
      (∀ b, MvPolynomial.aeval Z (L.rows (r.level i) R b) = 0) ∧
      ∀ d : ℕ, (matrix d (algebraMap k k) X (L.rows (r.level i) R)).map ψ =
        matrix d (algebraMap k ℂ_[p]) Z (L.rows (r.level i) R) := by
  have ht := target_solution (z := z) (P := P) hv F j
  have hc := coefficients F C L w hk hw (r.level i)
  exact jets L (w.comp C.ext.toQ) hc hx (marked_vanish hv F C.g L (r.level i)) ht.1 ht.2

end
end SectionConjecture.LogBound.TorusCharts
