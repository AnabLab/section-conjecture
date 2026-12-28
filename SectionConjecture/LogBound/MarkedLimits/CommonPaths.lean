import SectionConjecture.LogBound.MarkedLimits.PathPeriods
import SectionConjecture.LogBound.PathReadings.Assign

/-!
# A complex path through the nominated division point

Trmark 380–394, trperiod 1050–1089 and Lemma 14.1. Read the original
algebraic root at the selected complex place. A logarithm of that
root specifies a branch for the translated common endpoint. The
same choice gives the required division on the short level. The
arc uses its own torsion logarithm in the working box.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PathReadings

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

open MarkedCentres Marking PathCoordinates
open JointPlan.Centres.PeriodMarking PeriodBoxes
attribute [local instance] PathReadings.base

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p) [Algebra P.F ℂ]
  {L : Type} [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra P.F L]
  {φ : L →ₐ[P.F] ℂ_[p]} (e : Extension k φ.toRingHom)
  (V : Family (target P) P.a) (ι : k →ₐ[P.F] ℂ) (ψ : L →ₐ[P.F] ℂ)
  (hi : ι.comp (source P e) = ψ) {Y : V.B k} {q : P.A.Point L}

include hi in
/-- Project a translated section at any extension of the sample embedding. -/
theorem common_at (T : V.B k) (hY : P.A.map (source P e) q = proj P V Y) :
    points P.A ℂ (P.A.map ι (proj P V (T + Y))) =
      points P.A ℂ (P.A.map ι (proj P V T)) + points P.A ℂ (P.A.map ψ q) := by
  rw [map_add, map_add, ← hY, ← P.A.map_comp, hi, map_add]

variable {T : V.B k} {m j M : ℕ} {D : Marking.Tower}
    {β : Records (2 * P.a) D.n → P.A.Point L}
    {a : Mark (2 * P.a) (2 ^ (j + m)) (T + Y)}

include hi in
/-- The logarithm of the long root simultaneously realizes its
prescribed short root and the entire translated endpoint. -/
theorem projected_logs (ha : Nominated P e V (D := D) q β T M m j a)
    (v : Trace.Space P.a ≃ₗ[ℂ] (model P.A).Lie (Vertical.base P.F ℂ)) :
    ∃ y : Trace.Space P.a,
      (model P.A).exp (Vertical.base P.F ℂ) (v y) = points P.A ℂ (P.A.map ι (proj P V a.root)) ∧
      (model P.A).exp (Vertical.base P.F ℂ) (v ((2 ^ j : ℕ) • y)) =
        points P.A ℂ (P.A.map ψ q + P.A.map ι (proj P V (PathLifts.split M (2 ^ m) T))) ∧
      (model P.A).exp (Vertical.base P.F ℂ) (v ((2 ^ (j + m) : ℕ) • y)) =
        points P.A ℂ (P.A.map ι (proj P V (T + Y))) := by
  obtain ⟨y, hy⟩ := exists_box_log v (P.A.map ι (proj P V a.root))
  refine ⟨y, hy, ?_, ?_⟩
  · rw [map_nsmul, map_nsmul, hy, ← map_nsmul, ← map_nsmul, ha.root, map_add, ← P.A.map_comp, hi]
  · rw [map_nsmul, map_nsmul, hy, ← map_nsmul, ← map_nsmul, ← map_nsmul, a.projects]

end
end SectionConjecture.LogBound.PathReadings

namespace SectionConjecture.LogBound.MarkedLimits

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
  {α : Rate T.forms} {K : IntermediateField ℚ k} {ex : ℕ}
  {H : D.ListOnOpen z α K ex}
  {B : Disk l.T ℂ_[p]} {t i : ℕ}

open MeasureTheory OAI.NumberTheory.Transcendence
open PeriodBounds PeriodBounds.ExactCosts VolumeComparison Arith ReceiverCost
open scoped EmbeddingLaw
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking Vertical AGp.Mark JointPlan PeriodBoxes Sampling
attribute [local instance] Packet.positive

attribute [local instance] probability

variable [NumberField f.π.F] [Algebra f.π.F ℂ]

variable {d : ℕ} {R : Roof qbar Set.univ}

open RowAssembly RowLaws VolumeComparison.PriceSelection
open PadicSchanuel.LocalWeights Construction

variable {F : Prescription D} {e : Level r E B t d R F i}
  (sel : ℕ → ℕ) (y₀ : (e.stage.T.retain sel).experiment.Outcome)
open AffinePackets.Graph.Extensions

open JointPlan.Centres.PeriodMarking PathReadings
attribute [local instance] PathReadings.base

variable (C : MarkedCentres.Centre e.pkt (e.basePoint sel y₀).2.1 H)

/-- The tested complex embedding, viewed over the field of the projector. -/
abbrev commonEmbedding : k →ₐ[f.π.F] ℂ :=
  archPlace f.π.toProjector C.ext (e.basePoint sel y₀).2.2.1 (arch e sel y₀)
    (arch_eq e sel y₀)

local notation "atArch" => commonEmbedding sel y₀ C
local notation "projectAt" => proj f.π.toProjector l.φ.W.family

/-- Projecting the ordinary translated section gives the torsion
point plus precisely the division point used in the working box. -/
theorem arch_common_eq (T₀ : l.φ.W.family.B k) :
    points f.π.A ℂ (f.π.A.map atArch (projectAt (T₀ + sectionValue C))) =
      points f.π.A ℂ (archTorsion sel y₀ C T₀) + centre e sel y₀ := by
  exact common_at f.π.toProjector C.ext l.φ.W.family atArch (arch e sel y₀)
    (archPlace_comp f.π.toProjector C.ext (e.basePoint sel y₀).2.2.1
      (arch e sel y₀) (arch_eq e sel y₀)) T₀ (root_eq C)

variable {T₀ : l.φ.W.family.B k} {j M : ℕ}
    (a : Full C T₀ j) (ha : Assigned C T₀ M a)

variable (v : Trace.Space f.π.a ≃ₗ[ℂ] (model f.π.A).Lie (Vertical.base f.π.F ℂ))

local notation "N" => (2 ^ (j + r.level i) : ℕ)

include ha in
/-- Take the logarithm at the long root before specifying the two
period markings. Its intermediate multiple reads the nominated
short division, and its full multiple reads the common endpoint.
Every prescribed torsion branch gives the arc marking. -/
theorem exists_paths_of_assigned (hM : M ≠ 0) (ht : M • T₀ = 0) :
    ∃ y : Trace.Space f.π.a,
      (model f.π.A).exp (Vertical.base f.π.F ℂ) (v y) =
        points f.π.A ℂ (f.π.A.map atArch (projectAt a.root)) ∧
      (model f.π.A).exp (Vertical.base f.π.F ℂ) (v ((2 ^ j : ℕ) • y)) =
        points f.π.A ℂ (f.π.A.map (arch e sel y₀) (alternative e.pkt (e.basePoint sel y₀).2.1) +
          f.π.A.map atArch (projectAt (PathLifts.split M (2 ^ r.level i) T₀))) ∧
      (model f.π.A).exp (Vertical.base f.π.F ℂ) (v (N • y)) =
        points f.π.A ℂ (archTorsion sel y₀ C T₀) + centre e sel y₀ ∧
      ∀ x₀ : Trace.Space f.π.a, (model f.π.A).exp (Vertical.base f.π.F ℂ) (v x₀) =
        points f.π.A ℂ (archTorsion sel y₀ C T₀) →
        ∀ (B₀ : Trace.Basis f.π.a) (lower : Bool → Fin (2 * f.π.a) → ℂ),
        ∃ path : TorusSamples.Reserved.Paths (2 * f.π.a),
          path.basis false = fromBox B₀ ∧ path.basis true = fromBox (F.w.c.periods v).choose ∧
          path.log false = logFromBox (N • y) ∧ path.log true = logFromBox x₀ ∧
          path.lower = lower ∧ path.multiple = M := by
  have h := projected_logs f.π.toProjector C.ext l.φ.W.family atArch (arch e sel y₀)
    (archPlace_comp f.π.toProjector C.ext (e.basePoint sel y₀).2.2.1
      (arch e sel y₀) (arch_eq e sel y₀))
    (D := e.pkt.point.T) (a := a) (q := alternative e.pkt (e.basePoint sel y₀).2.1)
    (β := cycles e.pkt) (M := M) ha v
  exact ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1,
    h.choose_spec.2.2.trans (arch_common_eq sel y₀ C T₀),
    fun x₀ hx B₀ lower => exists_marked_paths sel y₀ C v hM ht x₀ hx B₀ (N • h.choose) lower⟩

end
end SectionConjecture.LogBound.MarkedLimits
