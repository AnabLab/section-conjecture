import SectionConjecture.LogBound.MarkedCentres.Identity
import SectionConjecture.LogBound.MarkedCentres.Constants

/-!
# The original input and the fixed coefficients at every offset

Equations (12.3)–(12.5). After choosing the reference branch,
use an arbitrary received embedding at any required offset on
the same alternative.
-/

namespace SectionConjecture.LogBound.MarkedCentres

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
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

variable {P : Packet r E D B W t i q} {a : P.Label} (C : Centre P a H)

variable (w : qbar →+* ℂ_[p]) {ν : Fin (2 * f.π.a) → ℤ}
  (hw : w.comp (subq P.point.C.sample.s.L) ∈ P.readings.event a ν)

include hw in
omit [IsAlgClosed k] [CharZero k] in
/-- The receiver has the indicated restriction to the full
ground field, also for nonzero offsets. -/
theorem restriction :
    (w.comp (subq P.point.C.sample.s.L)).comp
      (algebraMap (Stages.fixedField f E) P.point.C.sample.s.L) =
        (Stages.fixedField f E).val.toRingHom :=
  (P.readings.realizes a ν _ hw).elim fun _ h₀ =>
    h₀.elim fun _ h₁ => h₁.elim fun _ h => h.2.1

include hw in
omit [IsAlgClosed k] in
/-- The two embeddings act identically on every coefficient
included before drawing the marked sample. -/
theorem Centre.on_ground (a₀ : k) (ha : algebraMap k ℂ_[p] a₀ ∈ Stages.fixedField f E) :
    w (C.ext.toQ a₀) = algebraMap k ℂ_[p] a₀ :=
  constant C.ext C.agrees.1 w (restriction w hw) a₀ ha

include hw in
omit [IsAlgClosed k] in
/-- On the field of definition of the abelian variety the
receiver acts by the original inclusion. -/
theorem Centre.on_base (b₀ : f.π.F) :
    w (C.ext.toQ (f.π.incl b₀)) = (b₀ : ℂ_[p]) := by
  refine (Centre.on_ground C w hw _ ?_).trans (f.π.compatible b₀)
  rw [f.π.compatible]
  exact (Stages.fixedField f E).algebraMap_mem b₀

omit [IsAlgClosed k] in
/-- The ordinary centre gives the correct unmarked input at
every receiver with this label. -/
theorem Centre.receiver_input (b : (c.s ⊕ c.t) ⊕ Fin (model G).dim) :
    w (C.ext.toQ (C.v.g (D.inputSlot b))) =
      (w.comp (subq P.point.C.sample.s.L))
        (r.closedTuple E i P.point.Z.B P.point.C.sample.s b) :=
  congrArg w (Centre.ordinary_input C b)

end
end SectionConjecture.LogBound.MarkedCentres
