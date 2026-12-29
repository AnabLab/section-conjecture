import SectionConjecture.LogBound.SeedBridge.SectorDisplay
import SectionConjecture.LogBound.SeedEstimates.PhysicalGate

/-!
# Reserve the marked gate before descending the towers

Trmark 163–186. Select the finite nonvanishing test for the actual
paths on the refined desk. Its image in the final centre will be a
unit by the same comparison used for the towers.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags MarkedWires Function
open SAV AV Vertical TorusCharts

attribute [local instance] Clarity.holds

variable {K : IntermediateField ℚ ℂ} {Pd : Desk K → Prop} {D D₀ : Subtype Pd}
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R}
    [Tangent.Current] {N : Generators D₀} {B : Tests N} {ι : Type} [Finite ι]
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}
    {s : LivePlan (admissible D₀ B.selection) D}

/-- These are the path and cover clauses of `physical_gate` for this plan.
They include the ranks at a change of reference. -/
def CentralPlan.Reserved
    (_p : CentralPlan (admissible D₀ B.selection) D Y (shiftedFlag H d R) s)
    (c : JetChart t D.1)
    (closed : ∀ i j l, H.δ i (H.dlog (H.δ j) l) = H.δ j (H.dlog (H.δ i) l))
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π) (x : D.1.A) : Prop :=
    x ≠ 0 ∧
    (∃ a b : s.root.n.α → ℤ, ∀ W : Set D.1.Mark,
      W.Nonempty → IsCompact W → (∀ y ∈ W, D.1.eval y x ≠ 0) →
      ∃ (M L : EmbeddingReturn D.1 → BlockFrame s.root.n.α) (r C : ℝ), 0 < r ∧ 1 ≤ C ∧
        c.OnPath (E := D) W s.activeAtMark a M r C ∧
        c.OnPath (E := D) W (fun v => quiescent (s.root.shot v).H) b L r C ∧
        ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ u : EmbeddingReturn D.1, u.y ∈ W →
          (M u).Bounded K₀ ∧ (L u).Bounded K₀) ∧
    ∀ {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
        {G : AbVar k} {n : ℕ} {V : Vertical.Family G n} {O : OriginChart G}
        {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
        {sec : V.Normalized O} (P : U.Pullback sec)
        {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
        [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
        [Module.Free (Localization.Away P.d) (P.Cover A)]
        [Module.Finite (Localization.Away P.d) (P.Cover A)]
        [Algebra.Etale (Localization.Away P.d) (P.Cover A)]
        [Finite (Sol U.centre.toRingHom A)] (ι₀ : D.1.A →+* A),
        IsUnit (ι₀ x) →
        (∃ (u : Sol U.centre.toRingHom A) (ψ : k →+* ℂ),
          JetChart.OverGround D.1 (ψ.comp (u.toRingHom.comp ι₀))) →
        LivePlan.GateAt.{0,0} (P := P) (B := B) s Y c closed π onto ι₀ x

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

namespace SectionConjecture.LogBound.SeedBridge

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open SeedEstimates.CircleSeed.GeometricTree Ordinary PeriodFlags Filter

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D : Desk K} {h d R : ℕ}
    {N : Generators (initialDesk D)} {B : Tests N} {S : MarkedSource D h}

/-- Closedness of the coordinates of the actual shifted flag. -/
def MarkedSource.Closed (S : MarkedSource D h) : Prop :=
  ∀ i j l, S.T.δ i (S.T.dlog (S.T.δ j) l) = S.T.δ j (S.T.dlog (S.T.δ i) l)

/-- Register this test with `stage_tables`, before the choice of centre. -/
theorem SectorDisplay.reserve (A : SectorDisplay B S d R) (closed : S.Closed) :
    ∃ x, A.plan.Reserved (B := B) A.chart closed A.π A.onto x := by
  have : HodgeMetric.Rules := HodgeMetric.rules
  exact A.plan.physical_gate.{0,0} (B := B) A.chart closed A.π A.onto

end SectionConjecture.LogBound.SeedBridge
