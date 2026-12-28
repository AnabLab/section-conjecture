import SectionConjecture.LogBound.SeedEstimates.FactorialBand
import SectionConjecture.LogBound.SeedEstimates.RebasedTilt

/-!
# Both factorial landings in the registered window

The regularity tests hold on the whole compact set, including the chosen
reference. Compare the kernel ranks on that same window. The compact
moving estimate then works on either return and for every band.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Function JointPlan.Centres JointPlan.Centres.WireSide MarkedWires PeriodFlags

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d R : ℕ}
    {Y : Panel 2 D.1 (PeriodFlags.Ix h d R)} {H : FlagData K h}
    {p : CentralPlan ok D Y (shiftedFlag H d R) s}
    (a : DisplayColumns p) (b : a.u.Basis) (forgotten : a.u.forgotten.α → ℝ)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* D.1.A) (onto : Surjective π)

set_option maxHeartbeats 400000 in
/-- The pair input for factorial_landings, using the original issued
window twice. The subsequent finite path changes are applied locally. -/
theorem DisplayColumns.factorial_pair {x : D.1.A} (rank : a.RankedAt x)
    {W : Set D.1.Mark} (ne : W.Nonempty) (comp : IsCompact W)
    (reg : ∀ y ∈ W, D.1.eval y x ≠ 0)
    (win : (a.cold.live.table π onto).Window a.cold.live.plan)
    (hw : win.W = {p | p.y ∈ W}) (hb : win.b = 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (band : CentralBand) (V G₀ : FI),
      let side := a.side (band := band) b forgotten (band.neutralPolynomial h)
      ∀ pb pa : EmbeddingReturn D.1, pb.y ∈ W → pa.y ∈ W →
        pb ∈ win.W ∧ pa ∈ win.W ∧ Bare.Window.KernelRanks side win win pb pa ∧
        (∀ Q : BlockBases (FactorialColumns.systems V G₀ a.W h d R),
          win.Lands pb Q.moving.tape Q.dormantMoving.tape →
            side.MovingSimultaneous Q.moving C ∧ side.MovingSimultaneous Q.dormantMoving C) ∧
        (∀ Q : BlockBases (FactorialColumns.systems V G₀ a.W h d R),
          win.Lands pa Q.moving.tape Q.dormantMoving.tape →
            side.MovingSimultaneous Q.moving C ∧ side.MovingSimultaneous Q.dormantMoving C) := by
  have kern (band : CentralBand) (v : EmbeddingReturn D.1) (hv : v ∈ win.W)
      (w : EmbeddingReturn D.1) (hw' : w ∈ win.W) :
      Bare.Window.KernelRanks (a.side (band := band) b forgotten (band.neutralPolynomial h))
        win win v w := by
    rw [hw] at hv hw'
    exact rank.2.2 b (band := band) forgotten (band.neutralPolynomial h) π onto
      win win v w hb hb (reg v.y hv) (reg w.y hw')
  let base : CentralBand := ⟨0, 0, 0⟩
  obtain ⟨C, hC, bound⟩ := a.moving_bounds_at (band := base) b forgotten
    (base.neutralPolynomial h) π onto rank.1 rank.2.1 ne comp reg win hw hb (kern base)
  refine ⟨C, hC, ?_⟩
  intro band V G₀ side
  have move (v : EmbeddingReturn D.1) (Q : BlockBases (FactorialColumns.systems V G₀ a.W h d R))
      (land : win.Lands v Q.moving.tape Q.dormantMoving.tape) :
      side.MovingSimultaneous Q.moving C ∧ side.MovingSimultaneous Q.dormantMoving C := by
    obtain ⟨⟨L, eL, aL, bL⟩, ⟨M, eM, aM, bM⟩⟩ := bound v Q land
    exact ⟨⟨L, eL, ⟨aL.kernel, aL.rows⟩, bL⟩, ⟨M, eM, ⟨aM.kernel, aM.rows⟩, bM⟩⟩
  intro pb pa hp hq
  have hp' : pb ∈ win.W := by rw [hw]; exact hp
  have hq' : pa ∈ win.W := by rw [hw]; exact hq
  exact ⟨hp', hq', kern band pb hp' pa hq', move pb, move pa⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
