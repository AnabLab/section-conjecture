import SectionConjecture.LogBound.SeedEstimates.PreparedMovingWindows
import SectionConjecture.LogBound.SeedEstimates.CanonicalDegrees

/-!
# Choose the display radius before either compact neighbourhood

Only the finite list of degrees, the fixed marker and the order enter
the radius. The size bound for the moving matrices can be chosen later.
Two compact sets can use different windows with this same radius.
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
/-- The same degree and marker allowance works over every compact subset
of the regular locus, for all ordinary and arc frames. -/
theorem PreparedTilt.display_windows
    (F : AbelianPanel.Framed Y aB aN) (pow : PolynomialPower F.P a U)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* E.1.A) (onto : Function.Surjective π)
    (chart : JetChart t E.1)
    (down : ∀ i j, b.moving i j ≠ 0 → c.cols.marker i ≤ Sum.elim forgotten movingWeight j)
    (back : ∀ j i, b.project j i ≠ 0 → Sum.elim forgotten movingWeight j ≤ c.cols.marker i) :
    let l := c.cols.cold.live
    b.MovingCuts c.cols.marker forgotten ∧ b.SaturatedCuts c.cols.marker ∧
    ∃ (x : E.1.A) (P₀ : ℕ) (M : ℝ), x ≠ 0 ∧
      (∀ (energy extra : ℝ) {I X O : FI} {J : Ranks.Hodge h a R}
        (A : HodgeData (systems c.cols.W h a R I X O).shape J) j,
        |Restriction.Basis.listMarker A energy c.cols.marker j| ≤ (displayBand R P₀ energy M extra).radius) ∧
      (∀ (wb wa : (l.table π onto).Window l.plan) (v w : EmbeddingReturn E.1),
        wb.b = 1 → wa.b = 1 → E.1.eval v.y x ≠ 0 → E.1.eval w.y x ≠ 0 →
        ∀ {band : CentralBand} (poly : ∀ i, ShortTranslations.Frame h (band.band i).len),
          Bare.Window.KernelRanks (c.cols.side b forgotten poly) wb wa v w) ∧
      ∀ W : Set E.1.Mark, W.Nonempty → IsCompact W → (∀ w ∈ W, E.1.eval w x ≠ 0) →
      ∃ win : (l.table π onto).Window l.plan, win.W = {z | z.y ∈ W} ∧ win.b = 1 ∧
        win.Specializes ∧ win.SourceGoal ∧
        (∀ energy extra, win.degreeBound R ≤ (displayBand R P₀ energy M extra).radius) ∧
        (∀ z ∈ win.W, E.1.eval z.y x ≠ 0 ∧
          p.evaluate (E.1.eval z.y) = (chart.target (E.1.eval z.y)).shift (R : ℤ)) ∧
        ∃ C : ℝ, 1 ≤ C ∧
          ∀ {band : CentralBand} (poly : ∀ i, ShortTranslations.Frame h (band.band i).len)
            (v : EmbeddingReturn E.1) {I X O : FI} (Q : BlockBases (systems c.cols.W h a R I X O)),
            win.Lands v Q.moving.tape Q.dormantMoving.tape →
              (c.cols.side b forgotten poly).MovingSimultaneous Q.moving C ∧
              (c.cols.side b forgotten poly).MovingSimultaneous Q.dormantMoving C := by
  intro l
  obtain ⟨cut, sat, x, hx, ranks, n, m, e, k, windows⟩ :=
    c.bounded_windows b forgotten F pow π onto chart down back
  let P₀ := max (2 * R - 1) (max n (Finset.univ.sup fun j => (k j).natAbs))
  obtain ⟨M, bound⟩ := Finite.exists_le (fun j => |c.cols.marker j|)
  refine ⟨cut, sat, x, P₀, M, hx, ?_, ranks, ?_⟩
  · intro energy extra I X O J A j
    exact (Restriction.Basis.listMarker_le A energy bound j).trans (displayBand_radius R P₀ energy M extra).2
  · intro W hw hc reg
    obtain ⟨win, ⟨hm, _, deg⟩, mem, hb, hn, spec, src, read, moving⟩ := windows W hw hc reg
    refine ⟨win, mem, hb, spec, src, ?_, read, moving⟩
    intro energy extra
    apply le_trans _ (displayBand_radius R P₀ energy M extra).1
    unfold Bare.Window.degreeBound
    rw [hn, deg]
    refine max_le_max le_rfl (max_le_max le_rfl (Finset.sup_le fun i _ => ?_))
    exact Finset.le_sup (f := fun j => (k j).natAbs) (Finset.mem_univ (finCongr hm i))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
