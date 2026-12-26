import SectionConjecture.LogBound.CatalogueLevels.RetainedCentres
import SectionConjecture.LogBound.JointPlan.Centres.AdaptedTests
import SectionConjecture.LogBound.JointPlan.Centres.SelectedCentres

/-!
# The physical layer from the two sets of block bases

Lemma 17.1, trmark 7–63 and trrank 293–360. Pass the tests at the
retained mode to both displays and remember a nomination per selected
entry, before the distance functions or the shifts are supplied.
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

local instance adaptedCentresSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance adaptedCentresDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance adaptedCentresArena : Arena.Facts := Arena.Facts.holds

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

/-- Use one exponent adjustment on the whole table. The data retained
by the caller can include the original block input and its match with
the chosen nomination. Both presentations then use this table at every
distance function. Integral shifts are still required for the centres. -/
theorem centres_of_blocks (nom : Nominates) (hN : band.radius + 1 ≤ N)
    (hr : Module.finrank ℤ common.source.read.ker = Module.finrank ℤ arc.source.read.ker)
    (hd : 0 < d) (hR : d < R₀) (H : Ranks.Hodge (2 * f.π.a) d R₀)
    (ha : ∀ i, (arc.polynomial ((Register.schedule u r.round).scale i)).c = 0)
    (mode : ℕ) :
    let w := (Register.schedule u r.round).scale
    let k := (Register.retained u r.round).k
    let σ := fun i => (q.σ i : ℝ)
    let C' := Centres.Display.activeConstant C band.radius
    let n' := Centres.Display.dormantPower band.radius n
    ∀ extra : ∀ i, P.Γ i → (z : LiftMatrices W I X O (2 * f.π.a) d R₀) →
        z.Nomination common arc r.window.toBand energy (w i) (k i) → Type*,
    let keep := fun i x z => Nonempty (Σ t, extra i x z t)
    let test := P.centreTest common arc r.window.toBand energy w k H keep
    (∀ᶠ i in Y.L.toFilter, ready i (q.α i) (q.σ i) mode → ∀ x,
      ∃ s : LiftPairing.BlockInput common arc r.window.toBand energy v w k σ C n H I X O i,
        ∀ z t, s.Matches z t → Nonempty (extra i x z t)) →
    ∃ T : ∀ i, P.Γ i → Option (LiftMatrices W I X O (2 * f.π.a) d R₀),
      (∀ i x z, T i x = some z → test i x z) ∧
      Nonempty (∀ i x z, T i x = some z →
        P.SelectedCentres common arc r.window.toBand energy w k T extra H i x z) ∧
      ∀ D : ∀ i, P.Γ i → MeasuredFlags.Reference (2 * f.π.a) d → ℝ,
        let F := P.pairedFrame common arc v energy w k σ C' n' T D
        Y.Displays F band.width σ ∧
        (∀ᶠ i in Y.L.toFilter, F.good i = Set.univ ∧ ∀ x, ∃ z, T i x = some z ∧
          P.available common arc v energy w k σ C' n' test i x z) ∧
        ((∃ m m', let e := P.pairedPresentations common arc energy v w k σ C' n' T D ha m m'
          e.bounded Y.L.toFilter ∧ ∀ᶠ i in Y.L.toFilter, ∀ x ∈ F.good i, e.LiftsAt i x) →
          ∀ t₀ (L : F.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
            band.width r.window.lambda₀ σ t₀),
          L.HasCentres k (Register.retained u r.round).depth r.window.toBand R₀) := by
  intro w k σ C' n' extra keep test ht
  have hk := (Register.retained u r.round).increasing.tendsto_atTop.mono_left Y.free
  have hab : ∀ᶠ i in Y.L.toFilter, ready i (q.α i) (q.σ i) mode → ∀ x, ∃ z,
      P.available common arc v energy w k σ C' n' test i x z := by
    filter_upwards [ht, hk.eventually (eventually_ge_atTop 2)] with i hi hi₂ hready x
    obtain ⟨s, hs⟩ := hi hready x
    have hσ : 1 / 2 ≤ σ i :=
      le_trans (by norm_num : (1 / 2 : ℝ) ≤ 7 / 10)
        (r.window.toBand.admitted_common (q.admits i)).floor.le
    exact s.available P extra nom x hi₂ hσ hs
  obtain ⟨T, hT, hD⟩ := Y.centres_of_lifts common arc P v energy C' n' q hN hr hd hR H ha
    keep mode hab
  exact ⟨T, hT, ⟨fun _ _ _ hz =>
    P.selectedCentres common arc r.window.toBand energy w k T extra hT hz⟩, hD⟩

end PhysicalLayer

end
end SectionConjecture.LogBound.CatalogueLevels
