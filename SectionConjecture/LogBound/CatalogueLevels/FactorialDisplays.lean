import SectionConjecture.LogBound.CatalogueLevels.MarkedCentres
import SectionConjecture.LogBound.JointPlan.Centres.NominatedLift
import SectionConjecture.LogBound.SeedEstimates.FactorialBlocks
import SectionConjecture.LogBound.SeedEstimates.FinitePathBounds

/-!
# Physical displays on the retained factorial register

Keep the analytic windows and the three scalar lists fixed.
Only the final change of Betti coordinates can depend on the lift. The two geometric
readings may vary with the lift. The display and its nomination retain
the corresponding sources at the original common and arc marks.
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

local instance factorialDisplaysSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance factorialDisplaysDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance factorialDisplaysArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

open JointPlan.Centres Groups MarkedWires

attribute [local instance] fibreFintype LiftPairing.fibreNonempty

variable {u} {N l₀ R₀ : ℕ} (Y : PhysicalLayer u N l₀)
  {band : CentralBand}
  {S₀ E₀ K : Type} [CommRing S₀] [CommRing E₀] [Algebra S₀ E₀]
  [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Module.Free S₀ E₀] [Module.Finite S₀ E₀] [Algebra.Etale S₀ E₀] [Nontrivial E₀]
  (P : LiftPairing (S := S₀) E₀ K) (v : ℕ → K →+* ℂ)
  (energy : ℝ)
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open MarkedSystems FormalFlags DigitWindows Transport
open SeedEstimates.CircleSeed.GeometricTree SeedEstimates.CircleSeed.GeometricTree.Ordinary
open Restriction.Basis
open scoped Alphabet

attribute [local instance] Clarity.holds

variable [Tangent.Current] {K₁ : IntermediateField ℚ ℂ} {Pd : Desk K₁ → Prop}
    {ok : Ordinary.Inputs Pd} {Dd : Subtype Pd} {live : LivePlan ok Dd}
    {panel : Panel 2 Dd.1 (PeriodFlags.Ix (2 * f.π.a) d R₀)}
    {flag : ModuleFlag K₁ (PeriodFlags.Ix (2 * f.π.a) d R₀)}
    {plan : CentralPlan ok Dd panel flag live} (cols : DisplayColumns plan)
    (basis : cols.u.Basis) (forgotten : cols.u.forgotten.α → ℝ)
    (poly other : ∀ w, ShortTranslations.Frame (2 * f.π.a) (band.band w).len)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* Dd.1.A) (onto : Function.Surjective π)
    (wb wa : (cols.cold.live.table π onto).Window cols.cold.live.plan)

set_option maxHeartbeats 400000 in
/-- Choose the price and power from the common moving bound. The only
eventual input is membership in the two windows and a factorial lift,
on the whole fibre of the same pairing used to define the frame. -/
theorem factorial_displays (hN : band.radius + 1 ≤ N)
    (hd : 0 < d) (hR : d < R₀) (J : Ranks.Hodge (2 * f.π.a) d R₀)
    (zero : ∀ i, (other ((Register.schedule u r.round).scale i)).c = 0)
    (down : ∀ i j, basis.moving i j ≠ 0 → cols.marker i ≤ Sum.elim forgotten movingWeight j)
    (back : ∀ j i, basis.project j i ≠ 0 → Sum.elim forgotten movingWeight j ≤ cols.marker i)
    (V G₀ : FI) (prime : Nat.Primes) (power : ℕ) {H : Hall} (pass : Pass Dd.1 H)
    (logs : Fin (2 * f.π.a) → C(H.Mark, ℂ))
    {K₀ : Type} [Field K₀] [NumberField K₀] (β θ : K₀) (hβ : β ≠ 0) (c₀ : ℕ) (hc₀ : 0 < c₀)
    (sb : wb.Specializes) (sa : wa.Specializes) (srcb : wb.SourceGoal)
    (hb : wb.b = 1) (ha' : wa.b = 1)
    (db : wb.degreeBound R₀ ≤ band.radius) (da : wa.degreeBound R₀ ≤ band.radius)
    (hm : ∀ (A : HodgeData (FactorialColumns.systems V G₀ cols.W (2 * f.π.a) d R₀).shape J) j,
      |listMarker A energy cols.marker j| ≤ band.radius)
    {T : ℝ} (hT : 1 ≤ T) {Wb Wa : Set Dd.1.Mark} (comp : IsCompact Wb)
    (offsets : Set (Fin (2 * f.π.a) → ℤ)) (finite : offsets.Finite)
    (pair : ∀ pb pa : EmbeddingReturn Dd.1, pb.y ∈ Wb → pa.y ∈ Wa →
      pb ∈ wb.W ∧ pa ∈ wa.W ∧
      Bare.Window.KernelRanks (cols.side basis forgotten poly) wb wa pb pa ∧
      (∀ Q : WireSide.BlockBases (FactorialColumns.systems V G₀ cols.W (2 * f.π.a) d R₀),
        wb.Lands pb Q.moving.tape Q.dormantMoving.tape →
          (cols.side basis forgotten poly).MovingSimultaneous Q.moving T ∧
          (cols.side basis forgotten poly).MovingSimultaneous Q.dormantMoving T) ∧
      (∀ Q : WireSide.BlockBases
          (FactorialColumns.systems V G₀ cols.W (2 * f.π.a) d R₀),
        wa.Lands pa Q.moving.tape Q.dormantMoving.tape →
          (cols.side basis forgotten other).MovingSimultaneous Q.moving T ∧
          (cols.side basis forgotten other).MovingSimultaneous Q.dormantMoving T))
    (pb pa : ∀ i, P.Γ i → EmbeddingReturn Dd.1)
    (δ : ∀ i, P.Γ i → Fin (2 * f.π.a) → ℤ)
    (test : ∀ i, P.Γ i → LiftPairing.PairTest (2 * f.π.a) d R₀) :
    let w := (Register.schedule u r.round).scale
    let κ := (Register.retained u r.round).k
    let σ := fun i => (q.σ i : ℝ)
    let main := cols.side basis forgotten poly
    let arc := cols.side basis forgotten other
    ∃ B : ℝ, 1 ≤ B ∧
    let n := main.matchedPower 1 2 B
    let C := WireSide.pairConstant d R₀ 1 n (FactorialColumns.factorialAllowance (Nat.card V.α) R₀)
    let I := FixedColumns.equations V G₀ R₀
    let X := FixedColumns.inputs V R₀
    let O := FixedColumns.output (FactorialColumns.withBasis V) R₀
    let Block := LiftPairing.BlockInput main arc r.window.toBand energy v w κ σ C n J I X O
    let localArc := fun i (x : P.Γ i) => wa.rebase (basis.pathGL (PeriodFlags.translateGL d (δ i x)))
    (∀ᶠ i in Y.L.toFilter, ∀ x, (pb i x).y ∈ Wb ∧ (pa i x).y ∈ Wa ∧
      δ i x ∈ offsets ∧ cols.TestedLift V G₀ J r.window.toBand prime power pass logs β θ hβ c₀ v i (κ i) (σ i)
        (pb i x) (pa i x) (δ i x) (test i x)) →
    ∃ Z : ∀ i, P.Γ i → Option (LiftMatrices cols.W I X O (2 * f.π.a) d R₀),
      let F := P.pairedFrame main arc v energy w κ σ (Centres.Display.activeConstant C band.radius)
        (Centres.Display.dormantPower band.radius n) Z (fun _ _ _ => 0)
      Y.Displays F band.width σ ∧
      (∀ᶠ i in Y.L.toFilter, F.good i = Set.univ ∧ ∀ x, ∃ z, Z i x = some z ∧ z.H = J ∧
        wb.Source (pb i x) z.common ∧ (localArc i x).Source (pa i x) z.arc ∧
        z.common.moving = cols.marker ∧ z.arc.moving = cols.marker ∧
        ∃ (s : Block i) (t : z.Nomination main arc r.window.toBand energy (w i) (κ i)),
          Bare.Window.AtBoth wb (localArc i x) (pb i x) (pa i x) s ∧ s.Matches z t ∧ s.ScalarTapes ∧
          test i x s.data s.main s.arc s.F s.G) ∧
      ∀ t₀ (L : F.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
        band.width r.window.lambda₀ σ t₀),
        L.HasCentres κ (Register.retained u r.round).depth r.window.toBand R₀ := by
  intro w κ σ main arc
  obtain ⟨B, hB, le, bounded⟩ := Bare.Window.finite_path_bounds
    (D := cols.cold.live.table π onto) (d := cols.cold.live.plan) arc hT finite
  refine ⟨B, hB, ?_⟩
  intro n C I X O Block localArc lifts
  obtain ⟨cut, hcut⟩ := WireSide.cut_of_adapted main cols.marker down back
  have cuts : basis.MovingCuts cols.marker forgotten := by
    rw [← hcut]
    exact cut.moving
  have blocks := cols.eventually_factorial_blocks (L := K) (band := band)
    basis forgotten poly other π onto wb wa
    V G₀ J r.window.toBand energy prime power pass logs β θ hβ c₀ hc₀ cuts
    sa srcb hb ha' db da hm hB comp offsets (fun p₁ p₂ u₁ u₂ => by
      obtain ⟨hp, hq, ranks, left, right⟩ := pair p₁ p₂ u₁ u₂
      refine ⟨hp, hq, ranks, ?_, bounded wa sa p₂ hq (I := I) (X := X) (O := O) right⟩
      intro Q eq
      obtain ⟨a₀, b₀⟩ := left Q eq
      exact ⟨a₀.mono le, b₀.mono le⟩) Y.free q v w pb pa δ test lifts
  let cut' : arc.Cut := ⟨cut.marker, cut.moving, cut.saturated⟩
  let keep := fun i (x : P.Γ i) (g : Block i) =>
    Bare.Window.AtBoth wb (localArc i x) (pb i x) (pa i x) g ∧
      g.μ = cols.marker ∧ g.ν = cols.marker ∧ g.ScalarTapes ∧ test i x g.data g.main g.arc g.F g.G
  have all : ∀ᶠ i in Y.L.toFilter, ∀ x, ∃ g : Block i, keep i x g ∧
      cut.Covers g.μ ∧ cut'.Covers g.ν := by
    filter_upwards [blocks] with i hi x
    obtain ⟨g, both, left, right, scalar⟩ := hi x
    refine ⟨g, ⟨both, left, right, scalar⟩, ?_, ?_⟩
    · rw [left, ← hcut]
      exact fun _ _ h => h
    · rw [right, ← hcut]
      exact fun _ _ h => h
  obtain ⟨Z, display, large, centres⟩ := Y.centres_of_cuts main arc P v energy C n q
    nominatedLift hN rfl hd hR J zero (fun _ => cut) (fun _ => cut') keep all
  refine ⟨Z, display, ?_, centres⟩
  filter_upwards [large] with i hi
  refine ⟨hi.1, fun x => ?_⟩
  obtain ⟨z, hz, hJ, g, t, ⟨both, left, right, scalar⟩, matched⟩ := hi.2 x
  have spec : (localArc i x).Specializes := sa
  obtain ⟨src, src'⟩ := both.sources sb spec matched
  exact ⟨z, hz, hJ, src, src', matched.moving.trans left, matched.arcMoving.trans right,
    g, t, both, matched, scalar⟩

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
