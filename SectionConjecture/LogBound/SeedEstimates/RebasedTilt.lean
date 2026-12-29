import SectionConjecture.LogBound.SeedEstimates.RegisteredBounds
import SectionConjecture.LogBound.SeedEstimates.BeforeRebaseRanks
import SectionConjecture.LogBound.SeedEstimates.PreparedTilt
import SectionConjecture.LogBound.PeriodFlags.SignedPowers
import SectionConjecture.LogBound.PeriodFlags.JetRebaseMap

/-!
# Preparing the display after choosing the Betti origin

The desk and the live input plan are fixed. Only the target changes.
The arithmetic marking, its adjusted lattice and the integral markers
are prepared for that target, after choosing the origin.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Function JointPlan.Centres MarkedWires PeriodFlags

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {h d R : ℕ} {T : FlagData K h} {t : FrameData T d R}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)}

/-- The last component of the preselected desk open, after fixing its
display and before choosing any splitting of the restriction. -/
abbrev DisplayColumns.RankedAt {p : CentralPlan ok D Y (shiftedFlag T d R) s}
    (a : DisplayColumns p) (x : D.1.A) : Prop :=
  s.MovingFramesAt x ∧ p.TargetRanksAt x ∧
  ∀ (b : a.u.Basis) {band : CentralBand} (forgotten : a.u.forgotten.α → ℝ)
    (poly : ∀ w, ShortTranslations.Frame h (band.band w).len)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)
    (wb wa : (a.cold.live.table π onto).Window a.cold.live.plan)
    (v w : EmbeddingReturn D.1),
    wb.b = 1 → wa.b = 1 → D.1.eval v.y x ≠ 0 → D.1.eval w.y x ≠ 0 →
      Bare.Window.KernelRanks (a.side b forgotten poly) wb wa v w

/-- The rank and continuity statements for the common desk open. -/
abbrev LivePlan.RebaseRanks (s : LivePlan ok D) (c : JetChart t D.1) (x : D.1.A)
    (Y : Panel 2 D.1 (PeriodFlags.Ix h d R)) : Prop :=
  ∀ {X : Panel 2 D.1 (PeriodFlags.Ix h d R)} (f : X.Map Y), f.dR = 1 →
    ∃ q : CentralPlan ok D X (shiftedFlag T d R) s,
      (∀ {L : Type} [Field L] (φ : D.1.A →+* L), φ x ≠ 0 →
        q.evaluate φ = (c.target φ).shift (R : ℤ)) ∧
      ((∀ m z, ∀ w ∈ jetCut h d R m, (X.P z).val *ᵥ w ∈ jetCut h d R m) →
        ∀ a : DisplayColumns q, a.RankedAt x)

variable {H : Hall} {r : Pass D.1 H} {A B Q : Panel 2 H (Unit ⊕ Fin h)}
    {U : Panel 2 H (Request h d)} {W : Panel 2 H (Request h (R - 1))}
    {units : Fin h → H.Aˣ} {z : Fin h → C(H.Mark, ℂ)}
    {hz : ∀ j v, Complex.exp (z j v) = H.eval v (units j)}

set_option maxHeartbeats 400000 in
/-- Apply with the map from `Standard.odd_reference`, its integral
system and the new standard panel's `weight` field. No second choice of
the original live inputs or of a principal desk open is involved. -/
theorem LivePlan.prepare_rebased_sized (s : LivePlan ok D) (c : JetChart t D.1) (x : D.1.A)
    (ranks : s.RebaseRanks c x ((tilt (jetSum (R := R) U W) R).pull r))
    (raw : PolynomialPower B d U) (torus : PolynomialPower Q (R - 1) W)
    (boundary : CommonBoundary hz Q) (u : A.Map B) (dr : u.dR = 1)
    (fixed : ∀ v j, (A.P v).val j (.inl ()) = if j = .inl () then 1 else 0)
    (integral : A.toArithmeticSystem.Integral)
    (weight : ∀ v k, (A.fiber v).W k = FlagInterpolation.std (-AbelianPanel.relativeWeight) (-k)) :
    ∃ V, PolynomialPower A d V ∧
      ∃ (q : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag T d R) s)
        (a : PreparedTilt q),
        (∀ {L : Type} [Field L] (φ : D.1.A →+* L), φ x ≠ 0 →
          q.evaluate φ = (c.target φ).shift (R : ℤ)) ∧ a.cols.RankedAt x ∧
        a.cols.W = FI.of (Fin (Fintype.card s.root.n.α)) := by
  obtain ⟨V, pow⟩ := signed_powers A d
  obtain ⟨f, hf⟩ := pow.tilted_rebase_map (R := R) raw u dr W r
  obtain ⟨q, ev, ker⟩ := ranks f hf
  obtain ⟨a, size⟩ := q.prepare_tilt_sized (integral.pull r) weight boundary pow torus
  exact ⟨V, pow, q, a, ev, ker (tilt_period_jetCut (R := R) (W := W) pow r fixed) a.cols, size⟩

set_option maxHeartbeats 400000 in
/-- Forget the chosen register size. -/
theorem LivePlan.prepare_rebased (s : LivePlan ok D) (c : JetChart t D.1) (x : D.1.A)
    (ranks : s.RebaseRanks c x ((tilt (jetSum (R := R) U W) R).pull r))
    (raw : PolynomialPower B d U) (torus : PolynomialPower Q (R - 1) W)
    (boundary : CommonBoundary hz Q) (u : A.Map B) (dr : u.dR = 1)
    (fixed : ∀ v j, (A.P v).val j (.inl ()) = if j = .inl () then 1 else 0)
    (integral : A.toArithmeticSystem.Integral)
    (weight : ∀ v k, (A.fiber v).W k = FlagInterpolation.std (-AbelianPanel.relativeWeight) (-k)) :
    ∃ V, PolynomialPower A d V ∧
      ∃ (q : CentralPlan ok D ((tilt (jetSum (R := R) V W) R).pull r) (shiftedFlag T d R) s)
        (a : PreparedTilt q),
        (∀ {L : Type} [Field L] (φ : D.1.A →+* L), φ x ≠ 0 →
          q.evaluate φ = (c.target φ).shift (R : ℤ)) ∧ a.cols.RankedAt x := by
  obtain ⟨V, pow, q, a, ev, rank, _⟩ := s.prepare_rebased_sized (r := r) c x ranks
    raw torus boundary u dr fixed integral weight
  exact ⟨V, pow, q, a, ev, rank⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
