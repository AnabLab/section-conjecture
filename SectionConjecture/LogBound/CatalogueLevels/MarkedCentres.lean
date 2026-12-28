import SectionConjecture.LogBound.CatalogueLevels.ClearedCentres
import SectionConjecture.LogBound.JointPlan.Centres.AdaptedCuts
import SectionConjecture.LogBound.SeedEstimates.MarkedLanding

/-!
# Retaining both original marks with one adapted integral diagram

Choose the integral basis and the retraction before testing any
representative. The common and arc polynomials can be different.
On the resulting physical frame the two source comparisons are at
the original marks of each lift, including after the changes of bases.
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

local instance markedCentresSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance markedCentresDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance markedCentresArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

open JointPlan.Centres Groups MarkedWires

attribute [local instance] fibreFintype LiftPairing.fibreNonempty

variable {u} {N l₀ R₀ : ℕ} (Y : PhysicalLayer u N l₀)
  {I X O : FI} {band : CentralBand}
  {S₀ E₀ K : Type} [CommRing S₀] [CommRing E₀] [Algebra S₀ E₀]
  [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Module.Free S₀ E₀] [Module.Finite S₀ E₀] [Algebra.Etale S₀ E₀] [Nontrivial E₀]
  (P : LiftPairing (S := S₀) E₀ K) (v : ℕ → K →+* ℂ)
  (energy C : ℝ) (n : ℕ)
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)


open SeedEstimates.CircleSeed.GeometricTree Restriction.Basis

variable {A₀ P₀ ι : Type} [CommRing A₀] [OAI.AlgebraicGeometry.ZilberPink.Tangent.Current] [Finite ι]
    {M : Bare A₀ P₀ ι} {plan : SeedEstimates.CircleSeed.GeometricTree.Plan
      M.φ M.root.n M.root.shot M.root.flag}
    (U₀ : Restriction M.root.n (2 * f.π.a) d R₀) (basis : U₀.Basis)
    (forgotten : U₀.forgotten.α → ℝ) (marker : M.root.n.α → ℝ)
    (poly other : ∀ w, ShortTranslations.Frame (2 * f.π.a) (band.band w).len)

local notation "mainSide" => (WireSide.mk U₀ basis forgotten poly :
  WireSide M.root.n (2 * f.π.a) d R₀ band)
local notation "otherSide" => (WireSide.mk U₀ basis forgotten other :
  WireSide M.root.n (2 * f.π.a) d R₀ band)

set_option maxHeartbeats 400000 in
/-- The marker is fixed on the entire population. Saturation and the
kernel comparisons for the two cuts are needed only once. The allowed
windows and marks can vary from one stage to the next. -/
theorem centres_of_marked_windows (nom : Nominates) (hN : band.radius + 1 ≤ N)
    (hd : 0 < d) (hR : d < R₀) (H : Ranks.Hodge (2 * f.π.a) d R₀)
    (ha : ∀ i, (other ((Register.schedule u r.round).scale i)).c = 0)
    (down : ∀ i j, basis.moving i j ≠ 0 → marker i ≤ Sum.elim forgotten movingWeight j)
    (back : ∀ j i, basis.project j i ≠ 0 → Sum.elim forgotten movingWeight j ≤ marker i)
    (wb wa : ℕ → M.Window plan) (pb pa : ∀ i, P.Γ i → P₀) :
    let w := (Register.schedule u r.round).scale
    let k := (Register.retained u r.round).k
    let σ := fun i => (q.σ i : ℝ)
    let C' := Centres.Display.activeConstant C band.radius
    let n' := Centres.Display.dormantPower band.radius n
    let Block := LiftPairing.BlockInput mainSide otherSide r.window.toBand energy v w k σ C n H I X O
    (∀ᶠ i in Y.L.toFilter, (wb i).Specializes ∧ (wa i).Specializes ∧
      ∀ x, ∃ s : Block i, Bare.Window.AtBoth (wb i) (wa i) (pb i x) (pa i x) s ∧
        s.μ = marker ∧ s.ν = marker) →
    ∃ T : ∀ i, P.Γ i → Option (LiftMatrices M.root.n I X O (2 * f.π.a) d R₀),
      let F := P.pairedFrame mainSide otherSide v energy w k σ C' n' T (fun _ _ _ => 0)
      Y.Displays F band.width σ ∧
      (∀ᶠ i in Y.L.toFilter, F.good i = Set.univ ∧ ∀ x, ∃ z, T i x = some z ∧ z.H = H ∧
        (wb i).Source (pb i x) z.common ∧ (wa i).Source (pa i x) z.arc ∧
        z.common.moving = marker ∧ z.arc.moving = marker ∧
        ∃ (s : Block i) (t : z.Nomination mainSide otherSide r.window.toBand energy (w i) (k i)),
          Bare.Window.AtBoth (wb i) (wa i) (pb i x) (pa i x) s ∧ s.Matches z t) ∧
      ∀ t₀ (L : F.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
        band.width r.window.lambda₀ σ t₀),
        L.HasCentres k (Register.retained u r.round).depth r.window.toBand R₀ := by
  intro w k σ C' n' Block blocks
  obtain ⟨cut, hcut⟩ := WireSide.cut_of_adapted mainSide marker down back
  let cut' : (otherSide).Cut := ⟨cut.marker, cut.moving, cut.saturated⟩
  let keep := fun i x (s : Block i) =>
    Bare.Window.AtBoth (wb i) (wa i) (pb i x) (pa i x) s ∧ s.μ = marker ∧ s.ν = marker
  have all : ∀ᶠ i in Y.L.toFilter, ∀ x, ∃ s : Block i, keep i x s ∧
      cut.Covers s.μ ∧ cut'.Covers s.ν := by
    filter_upwards [blocks] with i hi x
    obtain ⟨s, both, left, right⟩ := hi.2.2 x
    refine ⟨s, ⟨both, left, right⟩, ?_, ?_⟩
    · rw [left, ← hcut]
      exact fun _ _ h => h
    · rw [right, ← hcut]
      exact fun _ _ h => h
  obtain ⟨T, display, large, centres⟩ := Y.centres_of_cuts mainSide otherSide P v energy C n q
    nom hN rfl hd hR H ha (fun _ => cut) (fun _ => cut') keep all
  refine ⟨T, display, ?_, centres⟩
  filter_upwards [blocks, large] with i hi hT
  refine ⟨hT.1, fun x => ?_⟩
  obtain ⟨z, hz, hH, s, t, ⟨both, left, right⟩, matchZ⟩ := hT.2 x
  obtain ⟨src, src'⟩ := both.sources hi.1 hi.2.1 matchZ
  exact ⟨z, hz, hH, src, src', matchZ.moving.trans left, matchZ.arcMoving.trans right,
    s, t, both, matchZ⟩

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
