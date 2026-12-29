import SectionConjecture.LogBound.CatalogueLevels.FactorialLandings
import SectionConjecture.LogBound.CatalogueLevels.RetainedSeed
import SectionConjecture.LogBound.SeedEstimates.FactorialPair

/-!
# A single display band before the two readings are installed

The desk ranks and the integral basis determine a compact-window
comparison. The marker bound precedes the energy and excess width.
After this choice both the thermal series and the pairing can vary.
The entire original series is kept on the measured layer.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.CatalogueLevels

noncomputable section

open SAV AV SmallDivision Counterexample.Coordinates.Prepared
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Filter Topology Flags JointPlan Realization RowAssembly.Lists JointInputs RetainedTests
open MeasuredFlags OAI.AlgebraicGeometry.ZilberPink.Nonstandard

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t : ℕ}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ} {R : Roof qbar Set.univ}

local instance preparedLayerSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance preparedLayerDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance preparedLayerArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

open JointPlan.Centres Groups MarkedWires

attribute [local instance] fibreFintype LiftPairing.fibreNonempty

variable {R₀ : ℕ}

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open MarkedSystems FormalFlags DigitWindows Transport PeriodFlags
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open Restriction.Basis ProbeProducts JointPlan.Centres.WireSide
open scoped Alphabet

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K₁ : IntermediateField ℚ ℂ} {Pd : Desk K₁ → Prop}
    {ok : Ordinary.Inputs Pd} {Dd : Subtype Pd} {live : LivePlan ok Dd}
    {panel : Panel 2 Dd.1 (PeriodFlags.Ix (2 * f.π.a) d R₀)}
    {flag : FlagData K₁ (2 * f.π.a)}
    {plan : CentralPlan ok Dd panel (shiftedFlag flag d R₀) live}
    (prep : PreparedTilt plan)
    (basis : prep.cols.u.Basis) (forgotten : prep.cols.u.forgotten.α → ℝ)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* Dd.1.A) (onto : Function.Surjective π)
    (win : (prep.cols.cold.live.table π onto).Window prep.cols.cold.live.plan)

set_option maxHeartbeats 400000 in
/-- Install the display and its two bounded probes without changing the
thermal series. The choice of radius does not see the row embeddings,
the retained exponent or the prescribed test on the two witnesses. -/
theorem prepared_layer {x₀ : Dd.1.A} (rank : prep.cols.RankedAt x₀)
    {W : Set Dd.1.Mark} (ne : W.Nonempty) (comp : IsCompact W)
    (reg : ∀ y ∈ W, Dd.1.eval y x₀ ≠ 0)
    (hw : win.W = {p | p.y ∈ W}) (hb : win.b = 1)
    (spec : win.Specializes) (src : win.SourceGoal)
    (hd : 0 < d) (hR : d < R₀)
    (down : ∀ i j, basis.moving i j ≠ 0 → prep.cols.marker i ≤ Sum.elim forgotten movingWeight j)
    (back : ∀ j i, basis.project j i ≠ 0 → Sum.elim forgotten movingWeight j ≤ prep.cols.marker i)
    (cap : ℕ) :
    ∃ M : ℝ, (∀ j, |prep.cols.marker j| ≤ M) ∧ ∀ energy extra : ℝ,
    let band := displayBand R₀ (max (win.degreeBound R₀) (win.degreeBound R₀)) energy M
      (max (OrientationData.margin cap : ℝ) extra)
    (OrientationData.margin cap : ℝ) ≤ band.reach ∧
    (OrientationData.margin band.radius : ℝ) ≤ band.reach ∧ extra ≤ band.reach ∧
    band.twist = 200 * (R₀ : ℝ) + energy - R₀ ∧
    |200 * (R₀ : ℝ) + energy| ≤ (band.radius : ℝ) ∧
    (∀ g, (win.rebase g).degreeBound R₀ ≤ band.radius) ∧
    ∀ {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}
      (series : ThermalSamples.Series u) (l₀ : ℕ) (ultra : Ultrafilter ℕ)
      (_ : ultra.toFilter ≤ atTop),
    ∃ Y : PhysicalLayer u (band.radius + 1) l₀, Y.L = ultra ∧ Y.V = series ∧
    ∀ {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
      (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)
      {S₀ E₀ K : Type} [CommRing S₀] [CommRing E₀] [Algebra S₀ E₀]
      [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
      [Module.Free S₀ E₀] [Module.Finite S₀ E₀] [Algebra.Etale S₀ E₀] [Nontrivial E₀]
      (P : LiftPairing (S := S₀) E₀ K) (v : ℕ → K →+* ℂ)
      (V G₀ : FI) (prime : Nat.Primes) (power : ℕ) {H : Hall} (pass : Pass Dd.1 H)
      (logs : Fin (2 * f.π.a) → C(H.Mark, ℂ))
      {K₀ : Type} [Field K₀] [NumberField K₀] (β θ : K₀) (hβ : β ≠ 0) (c₀ : ℕ) (_ : 0 < c₀)
      (offsets : Set (Fin (2 * f.π.a) → ℤ)) (_ : offsets.Finite)
      (pb pa : ∀ i, P.Γ i → EmbeddingReturn Dd.1)
      (δ : ∀ i, P.Γ i → Fin (2 * f.π.a) → ℤ)
      (test : ∀ i, P.Γ i → LiftPairing.PairTest (2 * f.π.a) d R₀),
    let poly := band.neutralPolynomial (2 * f.π.a)
    let w := (Register.schedule u r.round).scale
    let κ := (Register.retained u r.round).k
    let σ := fun i => (q.σ i : ℝ)
    let main := prep.cols.side (band := band) basis forgotten poly
    let arc := prep.cols.side (band := band) basis forgotten poly
    (∃ J : Ranks.Hodge (2 * f.π.a) d R₀, (J.omitted = 0 ∨ J.omitted = d) ∧
      ∀ᶠ i in Y.L.toFilter, ∀ x, (pb i x).y ∈ W ∧ (pa i x).y ∈ W ∧
      δ i x ∈ offsets ∧ prep.cols.TestedLift V G₀ J r.window.toBand prime power pass logs β θ hβ c₀ v i (κ i) (σ i)
        (pb i x) (pa i x) (δ i x) (test i x)) →
    ∃ J : Ranks.Hodge (2 * f.π.a) d R₀, (J.omitted = 0 ∨ J.omitted = d) ∧
    ∃ B : ℝ, 1 ≤ B ∧
    let n := main.matchedPower 1 2 B
    let C := WireSide.pairConstant d R₀ 1 n (FactorialColumns.factorialAllowance (Nat.card V.α) R₀)
    let I := FixedColumns.equations V G₀ R₀
    let X := FixedColumns.inputs V R₀
    let O := FixedColumns.output (FactorialColumns.withBasis V) R₀
    let Block := LiftPairing.BlockInput main arc r.window.toBand energy v w κ σ C n J I X O
    let localArc := fun i (x : P.Γ i) => win.rebase (basis.pathGL (PeriodFlags.translateGL d (δ i x)))
    ∃ Z : ∀ i, P.Γ i → Option (LiftMatrices prep.cols.W I X O (2 * f.π.a) d R₀),
      let F := P.pairedFrame main arc v energy w κ σ (Centres.Display.activeConstant C band.radius)
        (Centres.Display.dormantPower band.radius n) Z (fun _ _ _ => 0)
      (∀ i, Module.finrank S₀ E₀ = Fintype.card (F.Γ i)) ∧
      ∃ retained ∈ Y.L.toFilter,
      ∃ tab : ∀ i, P.Γ i → Σ z : LiftMatrices prep.cols.W I X O (2 * f.π.a) d R₀,
        RawBlocks z.common × RawBlocks z.arc,
        let left := fun i x => LongBlocks.ofRaw (tab i x).1.data energy (tab i x).2.1
        let right := fun i x => LongBlocks.ofRaw (tab i x).1.data energy (tab i x).2.2
        Y.NominatedFrame (Z := Restriction.systems prep.cols.W (2 * f.π.a) d R₀ I X O)
          F band.radius band.width σ R₀ left right ∧
        (∀ i ∈ retained, F.good i = Set.univ ∧ ∀ x, ∃ z, Z i x = some z ∧ z.H = J ∧
          win.Source (pb i x) z.common ∧ (localArc i x).Source (pa i x) z.arc ∧
          ∃ (s : Block i) (m : z.Nomination main arc r.window.toBand energy (w i) (κ i)),
            Bare.Window.AtBoth win (localArc i x) (pb i x) (pa i x) s ∧ s.Matches z m ∧
            s.ScalarTapes ∧ test i x s.data s.main s.arc s.F s.G ∧ tab i x = ⟨z, m.common, m.arc⟩) ∧
        ∀ i ∈ retained, ∀ x,
          let a := tab i x
          win.Lands (pb i x) a.2.1.activeMoving a.2.1.dormantMoving ∧
          (localArc i x).Lands (pa i x) a.2.2.activeMoving a.2.2.dormantMoving ∧
          (∀ j, a.1.common.moving j = (prep.wt j : ℝ) / 2) ∧
          (∀ j, a.1.arc.moving j = (prep.wt j : ℝ) / 2) ∧
          FullLift.bounded band.radius (left i x) (F.mainFlags i x) ∧
          FullLift.bounded band.radius (right i x) (F.arcFlags i x) := by
  obtain ⟨C, hC, pair⟩ := prep.cols.factorial_pair basis forgotten π onto rank ne comp reg win hw hb
  obtain ⟨M, hm, bound⟩ := prep.cols.factorial_band π onto win win cap
  refine ⟨M, hm, ?_⟩
  intro energy extra band
  obtain ⟨reach, large, more, twist, shift, db, da, arc, markers⟩ := bound energy extra
  refine ⟨reach, large, more, twist, shift, arc, ?_⟩
  intro u series l₀ ultra free
  obtain ⟨Y, eq, keep⟩ := of_series (N := band.radius + 1) series (Nat.succ_pos _) l₀ ultra free
  refine ⟨Y, eq, keep, ?_⟩
  intro a₁ s₁ ready q S₀ E₀ K _ _ _ _ _ _ _ _ _ _ _ P v V G₀ prime power H pass logs
    K₀ _ _ β θ hβ c₀ hc₀ offsets finite pb pa δ test poly
  exact Y.factorial_landings (band := band) (Wb := W) (Wa := W) P v energy q prep.cols basis forgotten poly poly π onto win win
    le_rfl prep.wt prep.marker hd hR (band.neutral_zero _ _) down back V G₀ prime power pass logs
    β θ hβ c₀ hc₀ spec spec src hb hb db da (markers V G₀) hC comp offsets finite
    (pair band V G₀) pb pa δ test

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
