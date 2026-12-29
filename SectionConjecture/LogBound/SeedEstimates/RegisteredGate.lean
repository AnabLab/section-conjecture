import SectionConjecture.LogBound.SeedEstimates.DeskGate
import SectionConjecture.LogBound.SeedEstimates.RebasedTilt
import SectionConjecture.LogBound.SeedEstimates.RegisteredLegs

/-!
# Register the desk gate before choosing the spread

After finding a unit on the selected cover and a compatible point,
all later uses of the open refer to the same element of the desk.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags Function
open SAV AV Vertical TorusCharts

universe z v

variable {K : IntermediateField ℚ ℂ} {Pd : Desk K → Prop} {D D₀ : Subtype Pd}
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R}
    [Tangent.Current] {N : Generators D₀} {B : Tests N} {ι : Type} [Finite ι]
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n : ℕ} {V : Vertical.Family G n} {O : OriginChart G}
    {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
    {sec : V.Normalized O} (P : U.Pullback sec)
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    [Module.Free (Localization.Away P.d) (P.Cover A)]
    [Module.Finite (Localization.Away P.d) (P.Cover A)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover A)]

variable {s : LivePlan (admissible D₀ B.selection) D}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}

/-- The universal gate specialized to a finite cover of the spread. -/
structure LivePlan.GateAt (s : LivePlan (admissible D₀ B.selection) D)
    (Y : Panel 2 D.1 (PeriodFlags.Ix h d R)) (c : JetChart t D.1)
    (closed : ∀ i j l, H.δ i (H.dlog (H.δ j) l) = H.δ j (H.dlog (H.δ i) l))
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    (ι₀ : D.1.A →+* A) (x : D.1.A) : Prop where
  unit : IsUnit (ι₀ x)
  place : ∃ (u : Sol U.centre.toRingHom A) (ψ : k →+* ℂ),
    JetChart.OverGround D.1 (ψ.comp (u.toRingHom.comp ι₀))
  log : ∀ o, D.1.eval o x ≠ 0 → D.1.eval o (c.logGate closed) ≠ 0
  ranks : s.RebaseRanks c x Y
  landing : LivePlan.LandingAt.{z,v} (B := B) s π onto x
  legs : ∃ a b : s.root.n.α → ℤ, JetChart.LiftedFrameBound (P := P) c s π onto ι₀ x a b

set_option maxHeartbeats 400000 in
/-- Register `x` via `Setup.desk_spread` and specialize with the first
output of `JetChart.spread_reference_origins`. -/
theorem CentralPlan.register_gate [HodgeMetric.Rules]
    (p : CentralPlan (admissible D₀ B.selection) D Y (shiftedFlag H d R) s)
    (c : JetChart t D.1)
    (closed : ∀ i j l, H.δ i (H.dlog (H.δ j) l) = H.δ j (H.dlog (H.δ i) l))
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    [StronglyLocallyContractibleSpace D.1.Pt] [ConnectedSpace D.1.Pt] :
    ∃ x : D.1.A, x ≠ 0 ∧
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
          LivePlan.GateAt.{z,v} (P := P) (B := B) s Y c closed π onto ι₀ x := by
  obtain ⟨x, hx, log, land, ⟨a, b, lift⟩, ranks⟩ := p.desk_gate.{z,v} (B := B) c closed π onto
  refine ⟨x, hx, ?_⟩
  intro k _ _ _ _ G n V O T τ U sec P A _ _ _ _ _ _ _ _ ι₀ unit place
  exact ⟨unit, place, fun o => log (D.1.eval o), ranks, land, a, b, lift P ι₀⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
