import SectionConjecture.LogBound.CatalogueLevels.FactorialDisplays
import SectionConjecture.LogBound.CatalogueLevels.NominatedSplit
import SectionConjecture.LogBound.JointPlan.Centres.RawSource

/-!
# The two labelled landings of the factorial display

The table below supplies both the actual display and its probes.
Its law is the uniform law on the original pairing. In particular the
lift count used by the issued windows is the rank of that cover.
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

local instance factorialLandingsSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance factorialLandingsDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance factorialLandingsArena : Arena.Facts := Arena.Facts.holds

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
open Restriction.Basis ProbeProducts JointPlan.Centres.WireSide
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
theorem factorial_landings (hN : band.radius + 1 ≤ N)
    (wt : cols.W.α → ℤ) (mark : ∀ j, cols.marker j = (wt j : ℝ) / 2)
    (hd : 0 < d) (hR : d < R₀)
    (zero : ∀ i, (other ((Register.schedule u r.round).scale i)).c = 0)
    (down : ∀ i j, basis.moving i j ≠ 0 → cols.marker i ≤ Sum.elim forgotten movingWeight j)
    (back : ∀ j i, basis.project j i ≠ 0 → Sum.elim forgotten movingWeight j ≤ cols.marker i)
    (V G₀ : FI) (prime : Nat.Primes) (power : ℕ) {H : Hall} (pass : Pass Dd.1 H)
    (logs : Fin (2 * f.π.a) → C(H.Mark, ℂ))
    {K₀ : Type} [Field K₀] [NumberField K₀] (β θ : K₀) (hβ : β ≠ 0) (c₀ : ℕ) (hc₀ : 0 < c₀)
    (sb : wb.Specializes) (sa : wa.Specializes) (srcb : wb.SourceGoal)
    (hb : wb.b = 1) (ha' : wa.b = 1)
    (db : wb.degreeBound R₀ ≤ band.radius) (da : wa.degreeBound R₀ ≤ band.radius)
    (hm : ∀ {J : Ranks.Hodge (2 * f.π.a) d R₀} (A : HodgeData (FactorialColumns.systems V G₀ cols.W (2 * f.π.a) d R₀).shape J) j,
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
    (∃ J : Ranks.Hodge (2 * f.π.a) d R₀, (J.omitted = 0 ∨ J.omitted = d) ∧
      ∀ᶠ i in Y.L.toFilter, ∀ x, (pb i x).y ∈ Wb ∧ (pa i x).y ∈ Wa ∧
      δ i x ∈ offsets ∧ cols.TestedLift V G₀ J r.window.toBand prime power pass logs β θ hβ c₀ v i (κ i) (σ i)
        (pb i x) (pa i x) (δ i x) (test i x)) →
    ∃ J : Ranks.Hodge (2 * f.π.a) d R₀, (J.omitted = 0 ∨ J.omitted = d) ∧
    ∃ B : ℝ, 1 ≤ B ∧
    let n := main.matchedPower 1 2 B
    let C := WireSide.pairConstant d R₀ 1 n (FactorialColumns.factorialAllowance (Nat.card V.α) R₀)
    let I := FixedColumns.equations V G₀ R₀
    let X := FixedColumns.inputs V R₀
    let O := FixedColumns.output (FactorialColumns.withBasis V) R₀
    let Block := LiftPairing.BlockInput main arc r.window.toBand energy v w κ σ C n J I X O
    let localArc := fun i (x : P.Γ i) => wa.rebase (basis.pathGL (PeriodFlags.translateGL d (δ i x)))
    ∃ Z : ∀ i, P.Γ i → Option (LiftMatrices cols.W I X O (2 * f.π.a) d R₀),
      let F := P.pairedFrame main arc v energy w κ σ (Centres.Display.activeConstant C band.radius)
        (Centres.Display.dormantPower band.radius n) Z (fun _ _ _ => 0)
      (∀ i, Module.finrank S₀ E₀ = Fintype.card (F.Γ i)) ∧
      ∃ retained ∈ Y.L.toFilter,
      ∃ tab : ∀ i, P.Γ i → Σ z : LiftMatrices cols.W I X O (2 * f.π.a) d R₀,
        RawBlocks z.common × RawBlocks z.arc,
        let left := fun i x => LongBlocks.ofRaw (tab i x).1.data energy (tab i x).2.1
        let right := fun i x => LongBlocks.ofRaw (tab i x).1.data energy (tab i x).2.2
        Y.NominatedFrame (Z := Restriction.systems cols.W (2 * f.π.a) d R₀ I X O)
          F band.radius band.width σ R₀ left right ∧
        (∀ i ∈ retained, F.good i = Set.univ ∧ ∀ x, ∃ z, Z i x = some z ∧ z.H = J ∧
          wb.Source (pb i x) z.common ∧ (localArc i x).Source (pa i x) z.arc ∧
          ∃ (s : Block i) (m : z.Nomination main arc r.window.toBand energy (w i) (κ i)),
            Bare.Window.AtBoth wb (localArc i x) (pb i x) (pa i x) s ∧ s.Matches z m ∧
            s.ScalarTapes ∧ test i x s.data s.main s.arc s.F s.G ∧ tab i x = ⟨z, m.common, m.arc⟩) ∧
        ∀ i ∈ retained, ∀ x,
          let a := tab i x
          wb.Lands (pb i x) a.2.1.activeMoving a.2.1.dormantMoving ∧
          (localArc i x).Lands (pa i x) a.2.2.activeMoving a.2.2.dormantMoving ∧
          (∀ j, a.1.common.moving j = (wt j : ℝ) / 2) ∧
          (∀ j, a.1.arc.moving j = (wt j : ℝ) / 2) ∧
          FullLift.bounded band.radius (left i x) (F.mainFlags i x) ∧
          FullLift.bounded band.radius (right i x) (F.arcFlags i x) := by
  intro w κ σ main arc readings
  obtain ⟨J, step, lifts⟩ := readings
  obtain ⟨price, hp, build⟩ := Y.factorial_displays P v energy q cols basis forgotten
    poly other π onto wb wa hN hd hR J zero down back V G₀ prime power pass logs β θ hβ
    c₀ hc₀ sb sa srcb hb ha' db da hm hT comp offsets finite pair pb pa δ test
  refine ⟨J, step, price, hp, ?_⟩
  intro n C I X O Block localArc
  obtain ⟨Z, display, good, centres⟩ := build lifts
  refine ⟨Z, ?_⟩
  obtain ⟨kept, hkept, witness⟩ := good.exists_mem
  obtain ⟨count, retained, large, tab, nom, old, tests⟩ :=
    nominated_landings (Y := Y) (main := main) (arc := arc) (win := wb) (wa := wa)
      (v := v) (energy := energy) (C := Centres.Display.activeConstant C band.radius)
      (n := Centres.Display.dormantPower band.radius n) (C₀ := C) (n₀ := n) (H := J)
      (T := Z) P q sb sa hN wt mark pb pa δ display (by
        filter_upwards [good] with i hi
        refine ⟨hi.1, fun x => ?_⟩
        obtain ⟨z, hz, hJ, left, right, μ, ν, g, t₁, both, matched, _⟩ := hi.2 x
        exact ⟨z, hz, hJ, left, right, μ, ν, g, t₁, both, matched⟩) centres
  refine ⟨count, retained ∩ kept, inter_mem large hkept, tab, ?_⟩
  intro left right
  refine ⟨nom, ?_, fun i hi => tests i hi.1⟩
  intro i hi
  have fresh := witness i hi.2
  refine ⟨fresh.1, fun x => ?_⟩
  obtain ⟨z, hz, hJ, src, src', _, _, g, t₁, both, matched, scalar, holds⟩ := fresh.2 x
  obtain ⟨z', hz', _, _, _, _, t₂, _, _, eq⟩ := (old i hi.1).2 x
  have same : z' = z := Option.some.inj (hz'.symm.trans hz)
  subst z'
  refine ⟨z, hz, hJ, src, src', g, t₁, both, matched, scalar, holds, ?_⟩
  -- Both nominations have the very same raw blocks on this table entry.
  rw [eq, RawBlocks.eq t₂.common t₁.common, RawBlocks.eq t₂.arc t₁.arc]
  rfl

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
