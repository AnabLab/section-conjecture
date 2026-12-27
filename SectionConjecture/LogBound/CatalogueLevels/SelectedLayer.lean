import SectionConjecture.LogBound.CatalogueLevels.NominatedFrame
import SectionConjecture.LogBound.CatalogueLevels.AdaptedCentres
import SectionConjecture.LogBound.JointPlan.Centres.NominatedLift

/-!
# Select blocks for the full labelled reading

Trmark 7–63 and trrank 293–360. Keep the two decompositions and
their identified bases available at each selected lift. Use the
same saturated cuts for every lift at a given retained index.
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

local instance selectedLayerSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance selectedLayerDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance selectedLayerArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

open JointPlan.Centres Groups MarkedWires

open ProbeProducts

variable {u} {N l₀ R₀ : ℕ} (Y : PhysicalLayer u N l₀)

variable {W I X O : FI} {band : CentralBand}
  (common arc : WireSide W (2 * f.π.a) d R₀ band)
  {S₀ E₀ K : Type} [CommRing S₀] [CommRing E₀] [Algebra S₀ E₀]
  [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Module.Free S₀ E₀] [Module.Finite S₀ E₀] [Algebra.Etale S₀ E₀] [Nontrivial E₀]
  (P : LiftPairing (S := S₀) E₀ K) (v : ℕ → K →+* ℂ)
  (energy C : ℝ) (n : ℕ)
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)

local notation "ret₀" => Register.retained u r.round
local notation "sch₀" => Register.schedule u r.round
local notation "slope" => fun i => (q.σ i : ℝ)

set_option maxHeartbeats 400000 in
/-- A single selection from the geometric block inputs. The witness
retains both flags, the identification with the supplied bases and any
additional data of the marked frame. -/
theorem frame_of_inputs (hN : band.radius + 1 ≤ N)
    (hr : Module.finrank ℤ common.source.read.ker = Module.finrank ℤ arc.source.read.ker)
    (hd : 0 < d) (hR : d < R₀) (H : Ranks.Hodge (2 * f.π.a) d R₀)
    (ha : ∀ i, (arc.polynomial ((sch₀).scale i)).c = 0)
    (mc : ℕ → common.Cut) (ma : ℕ → arc.Cut) :
    let w := (sch₀).scale
    let k := (ret₀).k
    let C' := Centres.Display.activeConstant C band.radius
    let n' := Centres.Display.dormantPower band.radius n
    let Block := LiftPairing.BlockInput common arc r.window.toBand energy v w k slope C n H I X O
    ∀ keep : ∀ i, P.Γ i → Block i → Prop,
    (∀ᶠ i in Y.L.toFilter, ∀ x, ∃ s : Block i, keep i x s ∧
      (mc i).Covers s.μ ∧ (ma i).Covers s.ν) →
    let extra := fun i (x : P.Γ i) (z : LiftMatrices W I X O (2 * f.π.a) d R₀)
        (t : z.Nomination common arc r.window.toBand energy (w i) (k i)) =>
      {s : Block i // keep i x s ∧ s.Matches z t ∧ (mc i).Covers s.μ ∧ (ma i).Covers s.ν}
    ∃ (T : ∀ i, P.Γ i → Option (LiftMatrices W I X O (2 * f.π.a) d R₀))
      (pick : ∀ i x z, T i x = some z →
        P.SelectedCentres common arc r.window.toBand energy w k T extra H i x z),
      let F := P.pairedFrame common arc v energy w k slope C' n' T (fun _ _ _ => 0)
      let B := P.selectedBlocks common arc r.window.toBand energy w k T extra pick
      Y.NominatedFrame (Z := Restriction.systems W (2 * f.π.a) d R₀ I X O) F
        band.radius band.width slope R₀
        (fun i x => (B i x).1) (fun i x => (B i x).2) ∧
        ∀ᶠ i in Y.L.toFilter, ∀ x, ∃ z, T i x = some z := by
  intro w k C' n' Block keep blocks extra
  have retain : ∀ᶠ i in Y.L.toFilter, ready i (q.α i) (q.σ i) 0 → ∀ x,
      ∃ s : Block i, ∀ z t, s.Matches z t → Nonempty (extra i x z t) := by
    filter_upwards [blocks] with i hi _ x
    obtain ⟨s, hs, hc⟩ := hi x
    exact ⟨s, fun _ _ hm => ⟨⟨s, hs, hm, hc⟩⟩⟩
  obtain ⟨T, _, ⟨pick⟩, hD⟩ :=
    Y.centres_of_blocks common arc P v energy C n q nominatedLift hN hr hd hR H ha 0 extra retain
  have ht : ∀ᶠ i in Y.L.toFilter, ∀ x, P.success common arc v energy w k slope C' n' T i x := by
    filter_upwards [(hD (fun _ _ _ => 0)).2.1] with i hi x
    obtain ⟨z, hz, hv, valid, _⟩ := hi.2 x
    exact ⟨z, hz, hv, valid⟩
  refine ⟨T, pick, Y.nominated_frame common arc P v energy C' n' T q pick hN hr hd hR ha ht ?_,
    ht.mono fun i hi x => ?_⟩
  · refine Eventually.of_forall fun i => ⟨mc i, ma i, fun x z hz => ?_⟩
    obtain ⟨s, _, hm, hc, ha'⟩ := (pick i x z hz).witness
    rw [hm.moving, hm.arcMoving]
    exact ⟨hc, ha'⟩
  · obtain ⟨z, hz, _⟩ := hi x
    exact ⟨z, hz⟩

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
