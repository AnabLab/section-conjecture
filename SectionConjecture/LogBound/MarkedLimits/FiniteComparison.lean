import SectionConjecture.LogBound.PeriodBoxes.BoxPath
import SectionConjecture.LogBound.PathReadings.ArcMatrix
import SectionConjecture.LogBound.TorusLevels.AssignedRows

/-!
# The finite change of path coordinates at a retained draw

Trmark 426–434 and trperiod 1077–1089. Apply the two box comparisons
to an actual assigned marking. In the chart of the logarithm chosen
through the long root the common shift is zero. The arc shift comes
from the odd splitting, in the very same finite cycle coordinates.
All lower rows use these changes.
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

variable {T : V.B k} {m j M : ℕ} {D : Marking.Tower}
    {β : Records (2 * P.a) D.n → P.A.Point L}
    {a : Mark (2 * P.a) (2 ^ (j + m)) (T + Y)}

include hi in
/-- After applying the embedding to an assigned lift, the short
root and all the short cycles are still those of the sample. -/
theorem projected_short (ha : Nominated P e V (D := D) q β T M m j a) :
    (2 ^ j : ℕ) • P.A.map ι (proj P V a.root) =
      P.A.map ψ q + P.A.map ι (proj P V (PathLifts.split M (2 ^ m) T)) ∧
    ∀ u : Fin (2 * P.a) → ℤ,
      (2 ^ j : ℕ) • P.A.map ι (proj P V (a.basis.map (reduce (2 ^ (j + m)) u))) =
        P.A.map ψ (β (D.T • reduce D.n u)) := by
  constructor
  · rw [← map_nsmul, ha.root, map_add, ← P.A.map_comp, hi]
  intro u
  rw [← map_nsmul, ha.cycles, ← P.A.map_comp, hi]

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

open MarkedCentres

variable (C : Centre e.pkt (e.basePoint sel y₀).2.1 H)
  (T₀ : l.φ.W.family.B k) (M : ℕ) {j : ℕ} (a : Full C T₀ j)
  (v : Trace.Space f.π.a ≃ₗ[ℂ] (model f.π.A).Lie (Vertical.base f.π.F ℂ))

open PathCoordinates
open scoped Matrix

/-- Read the integer numerator in the same box as the arc logarithm.
This works for the actual paths entering assigned_locations. -/
theorem BoxLogs.numerator_period {g n m₀ : ℕ} {Λ : Trace.Basis g}
    {reads : Trace.Space g → Trace.Space g → Prop} (logs : BoxLogs g n m₀ Λ reads)
    (lower : Bool → Fin (2 * g) → ℂ) :
    Trace.period Λ (logs.paths lower).numerator = m₀ • logs.arcLog := by
  apply logFromBox.injective
  rw [map_nsmul]
  obtain ⟨_, hB, _, hl, _, hm⟩ := logs.spec Λ lower
  have hp := (logs.path Λ lower).period
  rw [hB, hl, hm, Nat.cast_smul_eq_nsmul] at hp
  exact hp


private theorem change_short {A : Type} [AddCommGroup A] {h n : ℕ} {Y : A}
    (b p : Mark h n Y) (z : b.shift p = 0) (m : ℕ) {t : A} {w : (Fin h → ℤ) → A}
    (he : m • p.root = t ∧ ∀ u', m • p.basis.map (reduce n u') = w u') :
    m • b.root = t ∧ ∀ u',
      m • b.basis.map ((PathCoordinates.matrix b.basis p.basis).val *ᵥ reduce n u') = w u' := by
  have hr := b.shift_eq p
  rw [z, map_zero, add_zero] at hr
  refine ⟨(congrArg (m • ·) hr.symm).trans he.1, fun u' => ?_⟩
  exact (congrArg (m • ·) (PathCoordinates.linear_map b.basis p.basis (reduce n u'))).trans (he.2 u')

private theorem shift_zero {F₀ : Type} [Field F₀] [Algebra F₀ ℂ] {A₀ : AbVar F₀}
    {g n : ℕ} (hn : 0 < n) {Y : A₀.Point ℂ} (B₀ : Trace.Basis g)
    (v₀ : Trace.Space g ≃ₗ[ℂ] (model A₀).Lie (Vertical.base F₀ ℂ))
    (u₀ : Trace.Space g) (b₀ p₀ : Mark (2 * g) n Y)
    (hc : ∀ (a' : Mark (2 * g) n Y)
        (x' : Records (2 * g) n) (u' : Fin (2 * g) → ℤ),
      b₀.pull a' x' = reduce n u' ↔
        (model A₀).exp (Vertical.base F₀ ℂ) (v₀ ((n : ℝ)⁻¹ • (n • u₀ - Trace.period B₀ u'))) =
          points A₀ ℂ (a'.point x'))
    (he : (model A₀).exp (Vertical.base F₀ ℂ) (v₀ u₀) = points A₀ ℂ p₀.root) :
    b₀.shift p₀ = 0 := by
  have hz : Trace.period B₀ 0 = 0 := by
    have ez : (fun i : Fin (2 * g) => ((0 : Fin (2 * g) → ℤ) i : ℝ)) = 0 := by
      funext i
      exact Int.cast_zero
    rw [Trace.period, ez, map_zero]
  have hp : b₀.pull p₀ 0 = reduce n 0 := by
    apply (hc p₀ 0 0).mpr
    rw [hz, sub_zero, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity),
      Mark.point, map_zero, sub_zero]
    exact he
  have hred : reduce n (0 : Fin (2 * g) → ℤ) = 0 := by
    funext i
    exact Int.cast_zero
  rwa [Mark.pull, Matrix.mulVec_zero, zero_add, hred] at hp

variable [IsAlgClosed k]

local notation "atArch" => commonEmbedding sel y₀ C
local notation "projectAt" => proj f.π.toProjector l.φ.W.family
local notation "N" => (2 ^ (j + r.level i) : ℕ)
local notation "Λ" => (Classical.choose (PeriodBoxes.Coordinates.periods F.w.c v))
local notation "intoBox" =>
  PathReadings.place f.π.toProjector l.φ.W.family atArch (n := N) (by positivity)

set_option maxHeartbeats 400000 in
/-- Apply the comparison of #3269 at the full multiple of the long
logarithm. Its marking has zero shift against the chosen long root.
The same invertible matrix modulo the full level recovers the short
cycles at the actual complex place. -/
theorem assigned_cycles (logs : OutcomeLogs sel y₀ C T₀ M a v)
    (ha : Assigned C T₀ M a)
    (b₀ : Mark (2 * f.π.a) N (f.π.A.map atArch (projectAt (T₀ + sectionValue C))))
    (hc : ∀ (a' : Mark (2 * f.π.a) N (f.π.A.map atArch (projectAt (T₀ + sectionValue C))))
        (x' : Records (2 * f.π.a) N) (u' : Fin (2 * f.π.a) → ℤ),
      b₀.pull a' x' = reduce N u' ↔
        (model f.π.A).exp (Vertical.base f.π.F ℂ)
            (v ((N : ℝ)⁻¹ • (N • logs.rootLog - Trace.period Λ u'))) =
          points f.π.A ℂ (a'.point x')) :
    let p₀ := intoBox a
    let L := PathCoordinates.matrix b₀.basis p₀.basis
    b₀.shift p₀ = 0 ∧
    (2 ^ j : ℕ) • b₀.root =
      f.π.A.map (arch e sel y₀) (alternative e.pkt (e.basePoint sel y₀).2.1) +
        f.π.A.map atArch (projectAt (PathLifts.split M (2 ^ r.level i) T₀)) ∧
    (∀ u' : Fin (2 * f.π.a) → ℤ,
      (2 ^ j : ℕ) • b₀.basis.map (L.val *ᵥ reduce N u') =
        f.π.A.map (arch e sel y₀)
          (PathReadings.cycles e.pkt (e.pkt.point.T.T • reduce e.pkt.point.T.n u'))) := by
  intro p₀ L
  have hzero := shift_zero (by positivity : 0 < N) Λ v logs.rootLog b₀ p₀ hc logs.values.1
  have he := archPlace_comp f.π.toProjector C.ext (e.basePoint sel y₀).2.2.1
    (arch e sel y₀) (arch_eq e sel y₀)
  have h := projected_short f.π.toProjector C.ext l.φ.W.family atArch (arch e sel y₀) he
    (D := e.pkt.point.T) (q := alternative e.pkt (e.basePoint sel y₀).2.1)
    (β := PathReadings.cycles e.pkt) (M := M) (T := T₀) (Y := sectionValue C)
    (m := r.level i) (j := j) (a := a) ha
  exact ⟨hzero, change_short b₀ p₀ hzero (2 ^ j) (w := fun u' => f.π.A.map (arch e sel y₀)
    (PathReadings.cycles e.pkt (e.pkt.point.T.T • reduce e.pkt.point.T.n u'))) h⟩

set_option maxHeartbeats 400000 in
/-- Use the zero common shift of `assigned_cycles`. In the chart of
the odd splitting, the same finite matrix acts on all markings and
the one integral numerator clears the displacement in every quotient.
The two hypotheses on the target bases and torsion come from #3269. -/
theorem assigned_arc_matrix (logs : OutcomeLogs sel y₀ C T₀ M a v)
    (hm : Odd M) (ht : M • T₀ = 0)
    (b₀ : Mark (2 * f.π.a) N (f.π.A.map atArch (projectAt (T₀ + sectionValue C))))
    (b₁ : Mark (2 * f.π.a) N (archTorsion sel y₀ C T₀))
    (hb : b₁.basis = b₀.basis)
    (hzero : b₀.shift (intoBox a) = 0)
    (htors : ∀ (m' : ℕ), Nat.Coprime N m' → ∀ n' : Fin (2 * f.π.a) → ℤ,
        Trace.period Λ n' = m' • logs.arcLog →
        ∀ a' : Mark (2 * f.π.a) N (archTorsion sel y₀ C T₀),
          a'.root = PathLifts.split m' N (archTorsion sel y₀ C T₀) ↔
            m' • b₁.shift a' = reduce N n') :
    let p₀ := intoBox a
    let L := PathCoordinates.matrix b₀.basis p₀.basis
    (∀ (a' : Full C T₀ j) (x' : Records (2 * f.π.a) N),
      b₀.pull (intoBox a') x' = L.val *ᵥ a.pull a' x') ∧
    ∃ a₁ : Mark (2 * f.π.a) N T₀,
      a₁.root = PathLifts.split M N T₀ ∧ a₁.basis = a.basis ∧
      (∀ (a' : Mark (2 * f.π.a) N T₀) (x' : Records (2 * f.π.a) N),
        b₁.pull (intoBox a') x' = L.val *ᵥ a₁.pull a' x' + b₁.shift (intoBox a₁)) ∧
      ∀ lower, M • b₁.shift (intoBox a₁) = reduce N (logs.paths lower).numerator ∧
        ∀ (W n₀ : ℕ) (eq : N = W * n₀) (hw : W ≠ 0) (hn : n₀ ≠ 0),
          M • (PathLifts.cut b₁ eq hw hn).shift (PathLifts.cut (intoBox a₁) eq hw hn) =
            reduce n₀ (logs.paths lower).numerator := by
  have hcop : Nat.Coprime N M := (Nat.coprime_two_left.mpr hm).pow_left _
  exact PathReadings.arc_matrix f.π.toProjector l.φ.W.family atArch
    (K := ℂ) (n := N) (h := 2 * f.π.a) (Y := T₀ + sectionValue C)
    (by positivity) a T₀ hcop ht b₀ b₁ hb hzero
    (J := Bool → Fin (2 * f.π.a) → ℂ)
    (fun lower => (logs.paths lower).numerator)
    (fun lower a' => (htors M hcop _ (logs.numerator_period lower) a').mp)

set_option maxHeartbeats 400000 in
/-- Construct both working-box markings from the assigned logarithms.
Their basis is the same transported standard basis. A single change
matrix reads the assigned short data, acts on every full marking
and records the torsion displacement on every shorter band. -/
theorem assigned_markings (logs : OutcomeLogs sel y₀ C T₀ M a v)
    (ha : Assigned C T₀ M a) (hm : Odd M) (ht : M • T₀ = 0) :
    let _ : NeZero N := ⟨by positivity⟩
    ∃ (b₀ : Mark (2 * f.π.a) N (f.π.A.map atArch (projectAt (T₀ + sectionValue C))))
      (b₁ : Mark (2 * f.π.a) N (archTorsion sel y₀ C T₀)),
    b₀.basis = (Marking.Basis.standard (2 * f.π.a) N).transport F.w.c.loc.symm ∧
    b₁.basis = b₀.basis ∧
    let p₀ := intoBox a
    let L := PathCoordinates.matrix b₀.basis p₀.basis
    b₀.shift p₀ = 0 ∧
    (2 ^ j : ℕ) • b₀.root =
      f.π.A.map (arch e sel y₀) (alternative e.pkt (e.basePoint sel y₀).2.1) +
        f.π.A.map atArch (projectAt (PathLifts.split M (2 ^ r.level i) T₀)) ∧
    (∀ u' : Fin (2 * f.π.a) → ℤ,
      (2 ^ j : ℕ) • b₀.basis.map (L.val *ᵥ reduce N u') =
        f.π.A.map (arch e sel y₀)
          (PathReadings.cycles e.pkt (e.pkt.point.T.T • reduce e.pkt.point.T.n u'))) ∧
    (∀ (a' : Full C T₀ j) (x' : Records (2 * f.π.a) N),
      b₀.pull (intoBox a') x' = L.val *ᵥ a.pull a' x') ∧
    ∃ a₁ : Mark (2 * f.π.a) N T₀,
      a₁.root = PathLifts.split M N T₀ ∧ a₁.basis = a.basis ∧
      (∀ (a' : Mark (2 * f.π.a) N T₀) (x' : Records (2 * f.π.a) N),
        b₁.pull (intoBox a') x' = L.val *ᵥ a₁.pull a' x' + b₁.shift (intoBox a₁)) ∧
      ∀ lower, M • b₁.shift (intoBox a₁) = reduce N (logs.paths lower).numerator ∧
        ∀ (W n₀ : ℕ) (eq : N = W * n₀) (hw : W ≠ 0) (hn : n₀ ≠ 0),
          M • (PathLifts.cut b₁ eq hw hn).shift (PathLifts.cut (intoBox a₁) eq hw hn) =
            reduce n₀ (logs.paths lower).numerator := by
  let : NeZero N := ⟨by positivity⟩
  have h := logs.values.2.2.1.trans (arch_common_eq sel y₀ C T₀).symm
  have Hc := PeriodBoxes.boxPathGoal (A := f.π.A) (g := f.π.a) (n := N)
    (Y := f.π.A.map atArch (projectAt (T₀ + sectionValue C))) F.w.c v (N • logs.rootLog) h
  have Ha := PeriodBoxes.boxPathGoal (A := f.π.A) (g := f.π.a) (n := N)
    (Y := archTorsion sel y₀ C T₀) F.w.c v logs.arcLog logs.values.2.2.2
  have he := Ha.choose_spec.1.trans Hc.choose_spec.1.symm
  have hx := assigned_cycles sel y₀ C T₀ M a v logs ha Hc.choose Hc.choose_spec.2.1
  exact ⟨Hc.choose, Ha.choose, Hc.choose_spec.1, he, hx.1, hx.2.1, hx.2.2,
    assigned_arc_matrix sel y₀ C T₀ M a v logs hm ht Hc.choose Ha.choose he hx.1 Ha.choose_spec.2.2⟩

end
end SectionConjecture.LogBound.MarkedLimits
