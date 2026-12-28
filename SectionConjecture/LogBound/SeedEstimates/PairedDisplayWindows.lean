import SectionConjecture.LogBound.SeedEstimates.DisplayWindows

/-!
# A common display band and moving bound for two windows

The two compact sets of landings may differ. Fix the band before taking
the windows, then allow both the returns and short translations to vary.
The moving estimates have the argument order of DisplayColumns.torus_block.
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

def compactReturns {K : IntermediateField ℚ ℂ} {D : Desk K} (V : Set (EmbeddingReturn D)) : Prop :=
  V.Nonempty ∧ @IsCompact _ (TopologicalSpace.induced
    (fun v : EmbeddingReturn D => v.y) inferInstance) V

private theorem compactReturns_of_mark {K : IntermediateField ℚ ℂ} {D : Desk K}
    [Tangent.Current] {W : Set D.Mark} (ne : W.Nonempty) (hc : IsCompact W)
    {V : Set (EmbeddingReturn D)} (eq : V = {v | v.y ∈ W}) : compactReturns V := by
  letI : TopologicalSpace (EmbeddingReturn D) :=
    TopologicalSpace.induced (fun v : EmbeddingReturn D => v.y) inferInstance
  have ind : Topology.IsInducing (fun v : EmbeddingReturn D => v.y) := ⟨rfl⟩
  rw [eq]
  obtain ⟨z, hz⟩ := ne
  exact ⟨⟨⟨z, z, RingHom.id _, rfl⟩, hz⟩, (compact_landings ind hc).1⟩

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
/-- The regularity test and the two radius constants do not depend on the
compact sets. Both moving bases on each side use the same bound. -/
theorem PreparedTilt.paired_display_windows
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
      ∀ Wb Wa : Set E.1.Mark,
        Wb.Nonempty → IsCompact Wb → (∀ z ∈ Wb, E.1.eval z x ≠ 0) →
        Wa.Nonempty → IsCompact Wa → (∀ z ∈ Wa, E.1.eval z x ≠ 0) →
      ∃ (wb wa : (l.table π onto).Window l.plan) (T₀ : ℝ), 1 ≤ T₀ ∧
        wb.W = {v | v.y ∈ Wb} ∧ wa.W = {v | v.y ∈ Wa} ∧
        compactReturns wb.W ∧ compactReturns wa.W ∧
        wb.Specializes ∧ wa.Specializes ∧ wb.SourceGoal ∧ wa.SourceGoal ∧
        wb.b = 1 ∧ wa.b = 1 ∧
        (∀ energy extra, wb.degreeBound R ≤ (displayBand R P₀ energy M extra).radius ∧
          wa.degreeBound R ≤ (displayBand R P₀ energy M extra).radius) ∧
        ∀ pb pa : EmbeddingReturn E.1, pb.y ∈ Wb → pa.y ∈ Wa →
          pb ∈ wb.W ∧ pa ∈ wa.W ∧
          (E.1.eval pb.y x ≠ 0 ∧
            p.evaluate (E.1.eval pb.y) = (chart.target (E.1.eval pb.y)).shift (R : ℤ)) ∧
          (E.1.eval pa.y x ≠ 0 ∧
            p.evaluate (E.1.eval pa.y) = (chart.target (E.1.eval pa.y)).shift (R : ℤ)) ∧
          ∀ {band : CentralBand} (poly other : ∀ i, ShortTranslations.Frame h (band.band i).len),
            Bare.Window.KernelRanks (c.cols.side b forgotten poly) wb wa pb pa ∧
            (∀ {I X O : FI} (Q : BlockBases (systems c.cols.W h a R I X O)),
              wb.Lands pb Q.moving.tape Q.dormantMoving.tape →
                (c.cols.side b forgotten poly).MovingSimultaneous Q.moving T₀ ∧
                (c.cols.side b forgotten poly).MovingSimultaneous Q.dormantMoving T₀) ∧
            (∀ {I X O : FI} (Q : BlockBases (systems c.cols.W h a R I X O)),
              wa.Lands pa Q.moving.tape Q.dormantMoving.tape →
                (c.cols.side b forgotten other).MovingSimultaneous Q.moving T₀ ∧
                (c.cols.side b forgotten other).MovingSimultaneous Q.dormantMoving T₀) := by
  intro l
  obtain ⟨cuts, sat, x, P₀, M, hx, marker, ranks, windows⟩ :=
    c.display_windows (B := B) b forgotten F pow π onto chart down back
  refine ⟨cuts, sat, x, P₀, M, hx, marker, ?_⟩
  intro Wb Wa nb cb rb na ca ra
  obtain ⟨wb, eb, hb, sb, srcb, db, readb, Tb, hTb, boundb⟩ := windows Wb nb cb rb
  obtain ⟨wa, ea, ha, sa, srca, da, reada, Ta, _, bounda⟩ := windows Wa na ca ra
  refine ⟨wb, wa, max Tb Ta, hTb.trans (le_max_left _ _), eb, ea,
    compactReturns_of_mark nb cb eb, compactReturns_of_mark na ca ea, sb, sa, srcb, srca, hb, ha,
    fun energy extra => ⟨db energy extra, da energy extra⟩, ?_⟩
  intro pb pa hp hq
  have hpb : pb ∈ wb.W := by rw [eb]; exact hp
  have hpa : pa ∈ wa.W := by rw [ea]; exact hq
  refine ⟨hpb, hpa, readb pb hpb, reada pa hpa, ?_⟩
  intro band poly other
  refine ⟨ranks wb wa pb pa hb ha (rb _ hp) (ra _ hq) (band := band) poly, ?_, ?_⟩
  · intro I X O Q land
    obtain ⟨u, v⟩ := boundb (band := band) poly pb Q land
    exact ⟨u.mono (le_max_left _ _), v.mono (le_max_left _ _)⟩
  · intro I X O Q land
    obtain ⟨u, v⟩ := bounda (band := band) other pa Q land
    exact ⟨u.mono (le_max_right _ _), v.mono (le_max_right _ _)⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
