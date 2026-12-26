import SectionConjecture.LogBound.CatalogueLevels.AdaptedCentres
import SectionConjecture.LogBound.JointPlan.Centres.SelectedCuts

/-!
# A retained frame with simultaneous integral lifts

Trrank 293–360 and trsync 112–131. Take the two saturated cuts
on the original moving rows. They may vary with the stage but
must clear the columns on every block at that stage. The table
retains the block, its nomination and an arbitrary further test.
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

local instance clearedCentresSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance clearedCentresDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance clearedCentresArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

open JointPlan.Centres Groups MarkedWires

attribute [local instance] fibreFintype LiftPairing.fibreNonempty

variable {u} {N l₀ R₀ : ℕ} (Y : PhysicalLayer u N l₀)
  {W I X O : FI} {band : CentralBand}
  (common arc : WireSide W (2 * f.π.a) d R₀ band)
  {S₀ E₀ K : Type} [CommRing S₀] [CommRing E₀] [Algebra S₀ E₀]
  [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Module.Free S₀ E₀] [Module.Finite S₀ E₀] [Algebra.Etale S₀ E₀] [Nontrivial E₀]
  (P : LiftPairing (S := S₀) E₀ K) (v : ℕ → K →+* ℂ)
  (energy C : ℝ) (n : ℕ)
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)

/-- Choose both shifts from the original moving tests. The hypothesis
`keep` may specify the exact block used for each lift, for instance the
one coming from a common mode on the two lists. Neither shift depends
on the representative. The whole conclusion precedes the rays. -/
theorem centres_of_cuts (nom : Nominates) (hN : band.radius + 1 ≤ N)
    (hr : Module.finrank ℤ common.source.read.ker = Module.finrank ℤ arc.source.read.ker)
    (hd : 0 < d) (hR : d < R₀) (H : Ranks.Hodge (2 * f.π.a) d R₀)
    (ha : ∀ i, (arc.polynomial ((Register.schedule u r.round).scale i)).c = 0)
    (mc : ℕ → common.Cut) (ma : ℕ → arc.Cut) :
    let w := (Register.schedule u r.round).scale
    let k := (Register.retained u r.round).k
    let σ := fun i => (q.σ i : ℝ)
    let C' := Centres.Display.activeConstant C band.radius
    let n' := Centres.Display.dormantPower band.radius n
    let Block := LiftPairing.BlockInput common arc r.window.toBand energy v w k σ C n H I X O
    ∀ keep : ∀ i, P.Γ i → Block i → Prop,
    (∀ᶠ i in Y.L.toFilter, ∀ x, ∃ s : Block i, keep i x s ∧
      (mc i).Covers s.μ ∧ (ma i).Covers s.ν) →
    ∃ T : ∀ i, P.Γ i → Option (LiftMatrices W I X O (2 * f.π.a) d R₀),
      let F := P.pairedFrame common arc v energy w k σ C' n' T (fun _ _ _ => 0)
      Y.Displays F band.width σ ∧
      (∀ᶠ i in Y.L.toFilter, F.good i = Set.univ ∧ ∀ x, ∃ z, T i x = some z ∧ z.H = H ∧
        ∃ (s : Block i) (t : z.Nomination common arc r.window.toBand energy (w i) (k i)),
          keep i x s ∧ s.Matches z t) ∧
      ∀ t₀ (L : F.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
        band.width r.window.lambda₀ σ t₀),
        L.HasCentres k (Register.retained u r.round).depth r.window.toBand R₀ := by
  intro w k σ C' n' Block keep blocks
  let extra := fun i (x : P.Γ i) (z : LiftMatrices W I X O (2 * f.π.a) d R₀)
      (t : z.Nomination common arc r.window.toBand energy (w i) (k i)) =>
    {s : Block i // keep i x s ∧ s.Matches z t ∧ (mc i).Covers s.μ ∧ (ma i).Covers s.ν}
  have retain : ∀ᶠ i in Y.L.toFilter, ready i (q.α i) (q.σ i) 0 → ∀ x,
      ∃ s : Block i, ∀ z t, s.Matches z t → Nonempty (extra i x z t) := by
    filter_upwards [blocks] with i hi _ x
    obtain ⟨s, hs, hc⟩ := hi x
    exact ⟨s, fun _ _ hm => ⟨⟨s, hs, hm, hc⟩⟩⟩
  obtain ⟨T, _, ⟨selected⟩, hD⟩ :=
    Y.centres_of_blocks common arc P v energy C n q nom hN hr hd hR H ha 0 extra retain
  obtain ⟨display, large, centres⟩ := hD (fun _ _ _ => 0)
  refine ⟨T, display, ?_, centres ?_⟩
  · filter_upwards [large] with i hi
    refine ⟨hi.1, fun x => ?_⟩
    obtain ⟨z, hz, _⟩ := hi.2 x
    let s := selected i x z hz
    exact ⟨z, hz, s.hodge, s.witness.val, s.nomination, s.witness.property.1,
      s.witness.property.2.1⟩
  · refine P.shifts_of_selected common arc v energy w k σ C' n' T (fun _ _ _ => 0) ha ?_
    refine Eventually.of_forall fun i => ⟨mc i, ma i, fun x z hz => ?_⟩
    obtain ⟨s, _, hm, hc, ha'⟩ := (selected i x z hz).witness
    rw [hm.moving, hm.arcMoving]
    exact ⟨hc, ha'⟩

end PhysicalLayer

end
end SectionConjecture.LogBound.CatalogueLevels
