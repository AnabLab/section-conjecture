import SectionConjecture.LogBound.SeedEstimates.RebasedTilt
import SectionConjecture.LogBound.SeedEstimates.ColdLanding
import SectionConjecture.LogBound.SeedEstimates.BeforeRebaseRanks
import SectionConjecture.LogBound.SeedEstimates.LiftedFrameLegs
import SectionConjecture.LogBound.SeedEstimates.TranslatedTorusPair

/-!
# One principal open for a desk alternative

Choose this element for each ground copy before taking the common
spread. Subsequent rebasing, integral displays, finite test families
and compact landings do not affect the choice.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags MarkedWires Function
open SAV AV Vertical TorusCharts

attribute [local instance] Clarity.holds

universe z v

variable {K : IntermediateField ℚ ℂ} {Pd : Desk K → Prop} {D D₀ : Subtype Pd}
    {h d R : ℕ} {H : FlagData K h} {t : FrameData H d R}
    [Tangent.Current] {N : Generators D₀} {B : Tests N} {ι : Type} [Finite ι]
    {s : LivePlan (admissible D₀ B.selection) D}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}

set_option maxHeartbeats 400000 in
/-- The lifted frame statement remains on the original live plan.
Use `ColdCoordinates.lifted_legs` and `ColdCoordinates.landing_at`
once the integral display has been chosen. -/
theorem CentralPlan.desk_gate [HodgeMetric.Rules]
    (p : CentralPlan (admissible D₀ B.selection) D Y (shiftedFlag H d R) s)
    (c : JetChart t D.1)
    (closed : ∀ i j l, H.δ i (H.dlog (H.δ j) l) = H.δ j (H.dlog (H.δ i) l))
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    [StronglyLocallyContractibleSpace D.1.Pt] [ConnectedSpace D.1.Pt] :
    ∃ x : D.1.A, x ≠ 0 ∧
      (∀ {L : Type} [Field L] (φ : D.1.A →+* L), φ x ≠ 0 → φ (c.logGate closed) ≠ 0) ∧
      LivePlan.LandingAt.{z,v} (B := B) s π onto x ∧
      (∃ a b : s.root.n.α → ℤ,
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
          JetChart.LiftedFrameBound (P := P) c s π onto ι₀ x a b) ∧
      s.RebaseRanks c x Y := by
  obtain ⟨l, hl, a, b, legs⟩ := c.lifted_frame_open (B := B) s π onto
  obtain ⟨e, he, ranks⟩ := p.before_rebase_ranks_eval (s.returnCharts (B := B)) c
  obtain ⟨w, land⟩ := LivePlan.landing_at.{z,v} (B := B) s π onto
  obtain ⟨t₀, ht, targets⟩ := p.before_rebase_target_ranks (s.returnCharts (B := B))
  obtain ⟨g, hg, frames⟩ := s.moving_frames_open (B := B)
  let x := l * (e * (w * (c.logGate closed * (t₀ * g))))
  have hx : x ≠ 0 := mul_ne_zero hl (mul_ne_zero he (mul_ne_zero land.1
    (mul_ne_zero (c.logGate_ne closed) (mul_ne_zero ht hg))))
  have split {L : Type} [Field L] (φ : D.1.A →+* L) (hφ : φ x ≠ 0) :
      φ l ≠ 0 ∧ φ e ≠ 0 ∧ φ w ≠ 0 ∧ φ (c.logGate closed) ≠ 0 ∧ φ t₀ ≠ 0 ∧ φ g ≠ 0 := by
    simpa only [x, _root_.map_mul, mul_ne_zero_iff] using hφ
  refine ⟨x, hx, fun φ hφ => (split φ hφ).2.2.2.1,
    land.shrink hx (fun z h => (split _ h).2.2.1), ⟨a, b, ?_⟩, ?_⟩
  · intro k _ _ _ _ G n V O T τ U sec P A _ _ _ _ _ _ _ _ ι₀ r good
    exact legs P ι₀ r (fun u => (split (u.toRingHom.comp ι₀) (good u)).1)
  · intro X f hd
    obtain ⟨q, ev, eval, ker⟩ := ranks f hd
    refine ⟨q, fun φ hφ => eval φ (split φ hφ).2.1, ?_⟩
    intro stable cols
    refine ⟨?_, ?_, ?_⟩
    · intro W ne comp reg
      exact frames W ne comp (fun y hy => (split _ (reg y hy)).2.2.2.2.2)
    · intro v u hv hu
      exact targets f hd q ev stable v u (split _ hv).2.2.2.2.1 (split _ hu).2.2.2.2.1
    · intro b band forgotten poly ι _ π onto wb wa v w hb ha hv hw
      exact ker cols b forgotten poly π onto wb wa v w hb ha
        (split _ hv).2.1 (split _ hw).2.1 (band := band)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
