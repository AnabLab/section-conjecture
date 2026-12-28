import SectionConjecture.LogBound.SeedEstimates.MarkedDisplacement
import SectionConjecture.LogBound.SeedEstimates.RegisteredGate

/-!
# The registered desk open and the frame estimates along paths

Intersect the desk open with the frame test before passing to the
geometric cover. The degree functions for the two moving frames
are then fixed before the choice of a compact set or a marked path.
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
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}

/-- All three rank conditions restrict along a smaller principal open.
In particular the rebased plan itself does not change. -/
theorem LivePlan.RebaseRanks.shrink {ok : Inputs Pd} {s : LivePlan ok D}
    {c : JetChart t D.1} {x y : D.1.A} (ranks : s.RebaseRanks c x Y)
    (sub : ∀ {L : Type} [Field L] (φ : D.1.A →+* L), φ y ≠ 0 → φ x ≠ 0) :
    s.RebaseRanks c y Y := by
  intro X f hd
  obtain ⟨q, eval, ranked⟩ := ranks f hd
  refine ⟨q, fun φ hφ => eval φ (sub φ hφ), ?_⟩
  intro stable cols
  obtain ⟨frames, targets, ker⟩ := ranked stable cols
  refine ⟨?_, ?_, ?_⟩
  · intro W ne comp reg
    exact frames W ne comp (fun z hz => sub _ (reg z hz))
  · intro v w hv hw
    exact targets v w (sub _ hv) (sub _ hw)
  · intro b band forgotten poly ι _ π onto wb wa v w hb ha hv hw
    exact ker b forgotten poly π onto wb wa v w hb ha (sub _ hv) (sub _ hw) (band := band)

variable {s : LivePlan (admissible D₀ B.selection) D}

set_option maxHeartbeats 400000 in
/-- The same element can be used for the marked path bounds and for
all the requirements of the register on every later spread. -/
theorem CentralPlan.physical_gate [HodgeMetric.Rules]
    (p : CentralPlan (admissible D₀ B.selection) D Y (shiftedFlag H d R) s)
    (c : JetChart t D.1)
    (closed : ∀ i j l, H.δ i (H.dlog (H.δ j) l) = H.δ j (H.dlog (H.δ i) l))
    (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    [StronglyLocallyContractibleSpace D.1.Pt] [ConnectedSpace D.1.Pt] :
    ∃ x : D.1.A, x ≠ 0 ∧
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
          LivePlan.GateAt.{z,v} (P := P) (B := B) s Y c closed π onto ι₀ x := by
  obtain ⟨x, hx, log, land, ⟨a, b, lift⟩, ranks⟩ := p.desk_gate.{z,v} (B := B) c closed π onto
  obtain ⟨y, hy, a₀, b₀, paths⟩ := c.moving_on_paths_bounded (E := D) (B := B) s
  have hxy := mul_ne_zero hx hy
  have split {L : Type} [Field L] (φ : D.1.A →+* L) (hφ : φ (x * y) ≠ 0) :
      φ x ≠ 0 ∧ φ y ≠ 0 := by
    simpa only [_root_.map_mul, mul_ne_zero_iff] using hφ
  refine ⟨x * y, hxy, ⟨a₀, b₀, ?_⟩, ?_⟩
  · intro W ne comp reg
    exact paths W ne comp (fun o ho => (split _ (reg o ho)).2)
  intro k _ _ _ _ G n V O T τ U sec P A _ _ _ _ _ _ _ _ ι₀ unit place
  refine ⟨unit, place, fun o ho => log (D.1.eval o) (split _ ho).1,
    LivePlan.RebaseRanks.shrink (y := x * y) ranks (fun φ hφ => (split φ hφ).1),
    land.shrink hxy (fun o ho => (split _ ho).1), a, b, ?_⟩
  intro r good
  exact lift P ι₀ r (fun u => (split (u.toRingHom.comp ι₀) (good u)).1)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
