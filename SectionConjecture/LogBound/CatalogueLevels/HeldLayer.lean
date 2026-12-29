import SectionConjecture.LogBound.CatalogueLevels.RegisteredLayer
import SectionConjecture.LogBound.SeedEstimates.HeldWindows

/-!
# Reserve the physical windows before the register is used

Choose the common bound and the translated windows once, before the
thermal layer or the finite list of offsets. On the retained set keep
the offset of every lift and the specified event from the tape test.
The measured displays and their two nominations are those of the
original registered layer.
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
  {l : o.Charts f.π.toProjector}

variable [NumberField f.π.F] [Algebra f.π.F ℂ]
  {d : ℕ}

local instance heldLayerSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance heldLayerDigit : Digit := ⟨2, Nat.prime_two⟩

open PeriodBounds
local instance heldLayerArena : Arena.Facts := Arena.Facts.holds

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

open GeometricDetection Period SeedEstimates.CircleSeed.OrdinaryTree
open SeedCategory Vertical TorusCharts

universe z₁ v₁ v₂

variable [Tangent.Current] {K₁ : IntermediateField ℚ ℂ} {D₀ : Desk K₁}
    {src Dd : Subtype (principal D₀)} {gen : Generators src} {tests₀ : Tests gen}
    {live : LivePlan (admissible src tests₀.selection) Dd} {ι : Type} [Finite ι]
    {π : MvPolynomial ι ℚ →+* Dd.1.A} {onto : Function.Surjective π}
    {flag : FlagData K₁ (2 * f.π.a)} {td : FrameData flag d R₀}
    {panel : Panel 2 Dd.1 (PeriodFlags.Ix (2 * f.π.a) d R₀)}
    {plan : CentralPlan (admissible src tests₀.selection) Dd panel (shiftedFlag flag d R₀) live}
    {data : SystemData}
    {k₀ : Type} [Field k₀] [IsAlgClosed k₀] [CharZero k₀] [Algebra.IsAlgebraic ℚ k₀]
    {G₁ : AbVar k₀} {n : ℕ} {V₁ : Vertical.Family G₁ n} {O₁ : OriginChart G₁}
    {T₁ : V₁.B k₀} {τ : Type} {U₁ : ScalarChart (V := V₁) T₁ τ}
    {sec : V₁.Normalized O₁} {pull : U₁.Pullback sec}
    {A : Type} [CommRing A] [Algebra (Localization.Away U₁.h) A]
    [Module.Finite (Localization.Away U₁.h) A] [Algebra.Etale (Localization.Away U₁.h) A]
    [Module.Free (Localization.Away pull.d) (pull.Cover A)]
    [Module.Finite (Localization.Away pull.d) (pull.Cover A)]
    [Algebra.Etale (Localization.Away pull.d) (pull.Cover A)]
    {chart : JetChart td Dd.1} {ι₀ : Dd.1.A →+* A} {x₀ : Dd.1.A}
    {closed : ∀ i j l, flag.δ i (flag.dlog (flag.δ j) l) = flag.δ j (flag.dlog (flag.δ i) l)}

set_option maxHeartbeats 400000 in
/-- The two Boolean entries are indexed by the same offset. Only the
arc window changes its basis. The additional event can record the
physical readings at the intermediate mark for every lift. -/
theorem held_layer
    {basePanel : Panel 2 Dd.1 (PeriodFlags.Ix (2 * f.π.a) d R₀)}
    (gate : LivePlan.GateAt.{z₁,v₁} (P := pull) (B := tests₀) live basePanel chart closed
      π onto ι₀ x₀)
    {origin : Dd.1.Mark} {prep : PreparedTilt plan} {f₀ : Pass Dd.1 data.X.H}
    (ready₀ : PreparedTilt.RegisteredAt.{z₁,v₁,v₂} (P := pull) (B := tests₀) (Z := data)
      prep ι₀ chart closed π onto x₀ origin f₀)
    (hd : 0 < d) (hR : d < R₀) :
    let cold := prep.cols.cold.live
    ∃ (basis : prep.cols.u.Basis) (forgotten : prep.cols.u.forgotten.α → ℝ),
      (∀ j, forgotten j ∈ Set.range prep.cols.marker) ∧
      (∀ i j, basis.moving i j ≠ 0 → prep.cols.marker i ≤ Sum.elim forgotten movingWeight j) ∧
      (∀ j i, basis.project j i ≠ 0 → Sum.elim forgotten movingWeight j ≤ prep.cols.marker i) ∧
    ∃ (W : Set Dd.1.Mark) (m m' : cold.root.n.α → ℤ),
      W.Nonempty ∧ IsCompact W ∧ JetChart.LegsOn (P := pull) chart cold π onto ι₀ m m' W ∧
      (∀ y ∈ insert origin W, Dd.1.eval y x₀ ≠ 0) ∧
      ∀ tests : Set Dd.1.A, tests.Finite →
      ∃ (cap mref : ℕ) (r₀ : data.X.H.A), mref ≤ cap ∧ f₀.Inlet r₀ ∧ HomeOn data r₀ ∧
      ∃ win : (cold.table π onto).Window cold.plan,
        win.W = {p | p.y ∈ insert origin W} ∧ win.b = 1 ∧ win.Specializes ∧ win.SourceGoal ∧
        (∀ (e : Bool) (z₀ : Fin (2 * f.π.a) → ℤ),
          let view := if e then win.rebase (basis.pathGL (translateGL d z₀)) else win
          view.W = {p | p.y ∈ insert origin W} ∧ view.Specializes ∧
          LivePlan.HeldIssuedOn.{z₁,v₁,v₂} (B := tests₀) (Z := data) cold (insert origin W)
            view prep.wt cap mref f₀ r₀ tests) ∧
        (∀ y ∈ insert origin W, Dd.1.eval y (chart.logGate closed) ≠ 0) ∧
        (∀ v : EmbeddingReturn Dd.1, v.y ∈ insert origin W →
          plan.evaluate (Dd.1.eval v.y) = (chart.target (Dd.1.eval v.y)).shift (R₀ : ℤ)) ∧
    ∀ {E : IntermediateField f.π.F ℂ_[p]} {s : l.Multiple} {D : s.Ring c}
      {B : Disk l.T ℂ_[p]} {t : ℕ} {R : Roof qbar Set.univ}
      {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
      {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
      {u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule}
      {N l₀ : ℕ} (Y : PhysicalLayer u N l₀) {band : CentralBand} (energy : ℝ),
      band.radius + 1 ≤ N →
      FitsReference band R₀ (win.degreeBound R₀) energy (W := prep.cols.W) prep.cols.marker →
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
      (test : ∀ i, P.Γ i → LiftPairing.PairTest (2 * f.π.a) d R₀)
      (keep : ℕ → Prop) (_ : ∀ᶠ i in Y.L.toFilter, keep i),
    let poly := band.neutralPolynomial (2 * f.π.a)
    let w := (Register.schedule u r.round).scale
    let κ := (Register.retained u r.round).k
    let σ := fun i => (q.σ i : ℝ)
    let main := prep.cols.side (band := band) basis forgotten poly
    let arc := prep.cols.side (band := band) basis forgotten poly
    (∃ J : Ranks.Hodge (2 * f.π.a) d R₀, (J.omitted = 0 ∨ J.omitted = d) ∧
      ∀ᶠ i in Y.L.toFilter, ∀ x, (pb i x).y ∈ insert origin W ∧ (pa i x).y ∈ insert origin W ∧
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
      (∀ i ∈ retained, keep i ∧ ∀ x, δ i x ∈ offsets) ∧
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
  intro cold
  obtain ⟨basis, forgotten, weights, down, back, W, m, m', ne, comp, legs, reg, issue⟩ :=
    registered_layer (r := r) (l := l) ready₀ hd hR
  refine ⟨basis, forgotten, weights, down, back, W, m, m', ne, comp, legs, reg, ?_⟩
  intro tests fin
  obtain ⟨cap, mref, r₀, _, inlet, home, win, hw, hb, spec, source, live₀, shifts,
    log, eval, layers⟩ := issue tests fin
  obtain ⟨fuel, _, enough, reserve⟩ :=
    LivePlan.GateAt.held_windows.{z₁,v₁,v₂} (B := tests₀) (Z := data) gate prep cap mref
  obtain ⟨common, arcLive⟩ :=
    reserve W origin comp reg win hw hb spec basis forgotten down back live₀ shifts
  refine ⟨fuel, mref, r₀, enough, inlet, home, win, hw, hb, spec, source, ?_, log, eval, ?_⟩
  · intro e z₀
    cases e
    · exact ⟨hw, spec, common⟩
    · exact ⟨hw, (win.rebase_source (basis.pathGL (translateGL d z₀)) spec).1, arcLive z₀⟩
  intro E s D B t R a place ha hc z sel u N l₀ Y band energy hN fit
  intro a₁ s₁ ready q S₀ E₀ K _ _ _ _ _ _ _ _ _ _ _ P v V G₀ prime power H pass logs
    K₀ _ _ β θ hβ c₀ hc₀ offsets finite pb pa δ test keep large poly w κ σ main arc tested
  have run := layers (band := band) Y energy hN fit q P v V G₀ prime power pass logs
    β θ hβ c₀ hc₀ offsets finite pb pa δ test tested
  obtain ⟨J, hJ, cost, hcost, Z, size, retained, hr, tab, frame, selected, landed⟩ := run
  obtain ⟨_, _, all⟩ := tested
  let small := {i | i ∈ retained ∧ keep i ∧ ∀ x, δ i x ∈ offsets}
  have hs : small ∈ Y.L.toFilter := by
    filter_upwards [hr, large, all] with i hi hk ha
    exact ⟨hi, hk, fun x => (ha x).2.2.1⟩
  exact ⟨J, hJ, cost, hcost, Z, size, small, hs, fun _ hi => hi.2, tab, frame,
    fun i hi => selected i hi.1, fun i hi => landed i hi.1⟩

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
