import SectionConjecture.LogBound.SeedEstimates.RankedWindows
import SectionConjecture.LogBound.SeedEstimates.GeometricMovingBounds
import SectionConjecture.LogBound.AbelianPanel.Blocks

/-!
# A common open for ranked windows with bounded moving frames

The translation frames occur only in the scalar construction. Both the
rank comparison and the compact moving bound hold for all later choices.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period FlagRealization PeriodFlags Matrix SeedCategory.Pivot
open JointPlan.Centres JointPlan.Centres.WireSide Restriction Restriction.Basis MarkedWires
open AlgebraicGeometry CategoryTheory GeometricFamilies Cell

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}
    {s : LivePlan (admissible d B.selection) E}
    {h a R : ℕ} {T : FlagData K h} {t : FrameData T a R}
    {H : Hall} {U : Panel 2 H (Request h a)} {V : Panel 2 H (Request h (R - 1))}
    {r : Pass E.1 H}
    {p : CentralPlan (admissible d B.selection) E
      ((tilt (jetSum (R := R) U V) R).pull r) (shiftedFlag T a R) s}
    (c : PreparedTilt p) (b : c.cols.u.Basis) (forgotten : c.cols.u.forgotten.α → ℝ)
    {G : AGp (Sp H.E)} {Y : G.pt (Sp.pt (algebraMap H.E H.A))}
    {aB : Module.Basis (Fin h) ℚ ((single G.alg).HB (AbelianPanel.base H) ℚ 1)}
    {aN : Module.Basis (Fin h) H.E ((single G.alg).HN 1)}

set_option maxHeartbeats 400000 in
/-- Fix the open, ordering and degrees first. On each compact window a
single bound works for all returns and both nominated moving tapes. -/
theorem PreparedTilt.bounded_windows
    (F : AbelianPanel.Framed Y aB aN) (pow : PolynomialPower F.P a U)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* E.1.A) (onto : Function.Surjective π)
    (chart : JetChart t E.1)
    (down : ∀ i j, b.moving i j ≠ 0 → c.cols.marker i ≤ Sum.elim forgotten movingWeight j)
    (back : ∀ j i, b.project j i ≠ 0 → Sum.elim forgotten movingWeight j ≤ c.cols.marker i) :
    let l := c.cols.cold.live
    b.MovingCuts c.cols.marker forgotten ∧ b.SaturatedCuts c.cols.marker ∧
    ∃ x : E.1.A, x ≠ 0 ∧
      (∀ (wb wa : (l.table π onto).Window l.plan) (v w : EmbeddingReturn E.1),
        wb.b = 1 → wa.b = 1 → E.1.eval v.y x ≠ 0 → E.1.eval w.y x ≠ 0 →
        ∀ {band : CentralBand} (poly : ∀ i, ShortTranslations.Frame h (band.band i).len),
          Bare.Window.KernelRanks (c.cols.side b forgotten poly) wb wa v w) ∧
      ∃ (n m : ℕ) (e : Fin m ≃ l.root.n.α) (k : Fin m → ℤ),
      ∀ W : Set E.1.Mark, W.Nonempty → IsCompact W → (∀ w ∈ W, E.1.eval w x ≠ 0) →
      ∃ win : (l.table π onto).Window l.plan, (∃ hm : win.m = m,
        win.order = (finCongr hm).trans e ∧ win.deg = k ∘ finCongr hm) ∧
        win.W = {z | z.y ∈ W} ∧ win.b = 1 ∧ win.N = n ∧ win.Specializes ∧ win.SourceGoal ∧
        (∀ z ∈ win.W, E.1.eval z.y x ≠ 0 ∧
          p.evaluate (E.1.eval z.y) = (chart.target (E.1.eval z.y)).shift (R : ℤ)) ∧
        ∃ C : ℝ, 1 ≤ C ∧
          ∀ {band : CentralBand} (poly : ∀ i, ShortTranslations.Frame h (band.band i).len)
            (v : EmbeddingReturn E.1) {I X O : FI} (Q : BlockBases (systems c.cols.W h a R I X O)),
            win.Lands v Q.moving.tape Q.dormantMoving.tape →
              (c.cols.side b forgotten poly).MovingSimultaneous Q.moving C ∧
              (c.cols.side b forgotten poly).MovingSimultaneous Q.dormantMoving C := by
  intro l
  let band₀ : CentralBand := ⟨0, 0, 0⟩
  let poly₀ : ∀ i, ShortTranslations.Frame h (band₀.band i).len := fun _ => ⟨1, 0, 1, 0⟩
  have fixed (v : H.Mark) (i : Unit ⊕ Fin h) :
      (F.P.P v).val i (.inl ()) = if i = .inl () then 1 else 0 := by
    have col := congrArg (fun M : Matrix (Unit ⊕ Fin h) Unit ℂ => M i ()) (F.first v)
    rcases i with ⟨⟩ | i <;>
      simpa [AbelianPanel.inclusion, Matrix.mul_apply, Fintype.sum_sum_type] using col
  obtain ⟨cut, sat, x, hx, ranks, n, m, e, k, windows⟩ :=
    c.ranked_windows (B := B) (band := band₀) b forgotten poly₀ π onto chart down back
  obtain ⟨y, hy, moving⟩ :=
    c.cols.geometric_movingBounds (B := B) (band := band₀) b forgotten poly₀ π onto
      (tilt_period_jetCut (R := R) (W := V) pow r fixed)
  have both (z) (hz : E.1.eval z (x * y) ≠ 0) : E.1.eval z x ≠ 0 ∧ E.1.eval z y ≠ 0 := by
    rwa [_root_.map_mul, mul_ne_zero_iff] at hz
  refine ⟨cut, sat, x * y, mul_ne_zero hx hy, ?_, n, m, e, k, ?_⟩
  · intro wb wa v w hb ha hv hw band poly
    have h' := ranks wb wa v w hb ha (both _ hv).1 (both _ hw).1
    exact ⟨h'.active, h'.dormant⟩
  · intro W hw hc reg
    obtain ⟨win, order, mem, hb, hN, spec, src, eq⟩ :=
      windows W hw hc (fun z hz => (both _ (reg z hz)).1)
    obtain ⟨C, hC, bound⟩ := moving W hw hc (fun z hz => (both _ (reg z hz)).2) win mem hb
    refine ⟨win, order, mem, hb, hN, spec, src, ?_, C, hC, ?_⟩
    · exact fun z hz => ⟨reg z.y (by rw [mem] at hz; exact hz), (eq z hz).2⟩
    · intro band poly v I X O Q land
      obtain ⟨⟨L, eL, aL, bL⟩, ⟨M, eM, aM, bM⟩⟩ := bound v Q land
      exact ⟨⟨L, eL, ⟨aL.kernel, aL.rows⟩, bL⟩, ⟨M, eM, ⟨aM.kernel, aM.rows⟩, bM⟩⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
