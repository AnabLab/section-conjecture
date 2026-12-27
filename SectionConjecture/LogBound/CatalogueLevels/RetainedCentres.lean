import SectionConjecture.LogBound.CatalogueLevels.PairedLayer
import SectionConjecture.LogBound.JointPlan.Centres.RetainedLift

/-!
# From the retained centre data to the sampled profiles

Lemma 17.1, trrank 293–360 and Proof-ProbeGrids §§5–6.
Select the representatives once at a ready mode, with one Hodge
record before sampling. Use their two actual displays on every
slot, including slots of weight zero. The profiles then come from
the prescribed readings on the marked layer.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Frame.LayerDistances

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags Centres

attribute [local instance] Frame.finite Lifts.finite Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch}
  {N : ℕ} {vr : Grid.Rates} {G : GridInputs.Layer Q N vr}
  {S : MarkedWires.Shape} {h d R t : ℕ} {width ε : ℝ}
  {σ : ℕ → ℝ} {B : Scales.Band} {f : Frame S h d}
  (D : f.LayerDistances Q G width ε σ t) (u v : ℕ → ℕ)

/-- Pass witnesses on every good lift to every slot of the chosen
sample. The Hodge record is fixed before both profiles and their
measurements are specified. -/
theorem hasCentres_of_pairs {M : ℕ} (hd : 0 < d) (hR : d < R)
    (hr : f.Ranged M Q.Z.U) (H : Ranks.Hodge h d R)
    (p : Presentations (f.withDistances D.distance) sch.scale R)
    (hb : p.bounded Q.Z.U)
    (hp : ∀ᶠ i in Q.Z.U.toFilter, ∀ x ∈ f.good i, Nonempty (PairAt p B u H i x)) :
    D.HasCentres u v B R := by
  intro c _ U hU he _ z hz
  refine ⟨H, ?_⟩
  intro q hq hm ha _ _
  refine ⟨?_, ⟨hd, hR⟩, ⟨p, ?_, ?_⟩, ⟨M, ?_⟩, hm, ha⟩
  · rwa [he]
  · rwa [he]
  · rw [he, hq]
    filter_upwards [hp, hz] with i hi hg j
    exact hi _ (hg j)
  · rw [he]
    filter_upwards [hr.marker, hz] with i hi hg j
    exact hi _ (hg j)

end
end SectionConjecture.LogBound.JointPlan.Frame.LayerDistances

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

local instance retainedCentresSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance retainedCentresDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance retainedCentresArena : Arena.Facts := Arena.Facts.holds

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

/-- At a retained pair select one table for both displays and the centre
calculation. First choose the lifts. Next take shifts common to all
the good lifts. For every subsequent set of products and rays the
profile calculation uses the same two presentations and Hodge record.

Vanishing loss on this fixed cover eventually retains every lift.
The shift hypothesis is the conclusion of simultaneous integral
feasibility for the two reductions. The caller can use the retained
predicate `keep` on this very table to obtain that hypothesis. -/
theorem centres_of_lifts (hN : band.radius + 1 ≤ N)
    (hr : Module.finrank ℤ common.source.read.ker = Module.finrank ℤ arc.source.read.ker)
    (hd : 0 < d) (hR : d < R₀) (H : Ranks.Hodge (2 * f.π.a) d R₀)
    (ha : ∀ i, (arc.polynomial ((Register.schedule u r.round).scale i)).c = 0)
    (keep : ∀ i, P.Γ i → LiftMatrices W I X O (2 * f.π.a) d R₀ → Prop) (mode : ℕ) :
    let w := (Register.schedule u r.round).scale
    let k := (Register.retained u r.round).k
    let σ := fun i => (q.σ i : ℝ)
    let test := P.centreTest common arc r.window.toBand energy w k H keep
    (∀ᶠ i in Y.L.toFilter, ready i (q.α i) (q.σ i) mode → ∀ x, ∃ z,
      P.available common arc v energy w k σ C n test i x z) →
    ∃ T : ∀ i, P.Γ i → Option (LiftMatrices W I X O (2 * f.π.a) d R₀),
      (∀ i x z, T i x = some z → test i x z) ∧
      ∀ D : ∀ i, P.Γ i → MeasuredFlags.Reference (2 * f.π.a) d → ℝ,
        let F := P.pairedFrame common arc v energy w k σ C n T D
        Y.Displays F band.width σ ∧
        (∀ᶠ i in Y.L.toFilter, F.good i = Set.univ ∧ ∀ x, ∃ z, T i x = some z ∧
          P.available common arc v energy w k σ C n test i x z) ∧
        ((∃ m m', let e := P.pairedPresentations common arc energy v w k σ C n T D ha m m'
          e.bounded Y.L.toFilter ∧ ∀ᶠ i in Y.L.toFilter, ∀ x ∈ F.good i, e.LiftsAt i x) →
          ∀ t₀ (L : F.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
            band.width r.window.lambda₀ σ t₀),
          L.HasCentres k (Register.retained u r.round).depth r.window.toBand R₀) := by
  intro w k σ test ht
  obtain ⟨T, hT, hD⟩ := Y.displays_of_lifts common arc P v energy C n q hN hr test mode ht
  refine ⟨T, hT, fun D => ⟨hD D, ?_, ?_⟩⟩
  · let F := P.pairedFrame common arc v energy w k σ C n T D
    have hall : ∀ᶠ i in Y.L.toFilter, F.good i = Set.univ :=
      (Population.uniform_loss_tendsto_iff (Γ := P.Γ) F.good
        (LiftPairing.degree_pos (E := E₀) (P.common 0))
        (Eventually.of_forall fun i => (Sol.card (A := E₀) (P.common i)).le)).mp (hD D).loss
    filter_upwards [hall] with i hi
    refine ⟨hi, fun x => ?_⟩
    obtain ⟨z, hz, hv, hvalid⟩ :=
      (P.mem_pairedFrame_good common arc v energy w k σ C n T D i x).mp
        (Set.eq_univ_iff_forall.mp hi x)
    exact ⟨z, hz, hv, hvalid, hT i x z hz⟩
  rintro ⟨m, m', hb, hl⟩ t₀ L
  obtain ⟨M, _, h, _⟩ := (hD D).ranges
  let e := P.pairedPresentations common arc energy v w k σ C n T L.distance ha m m'
  refine L.hasCentres_of_pairs _ _ hd hR h.toRanged H e hb ?_
  filter_upwards [hl] with i hi x hx
  exact P.pairAt_of_centreTest common arc r.window.toBand energy v w k σ C n T
    L.distance ha m m' hT hx (hi x hx)

/-- Close the sampling step with the prescribed distances, using the
same layer for the profiles and the geometric comparisons. -/
theorem Displays.samples {Y : PhysicalLayer u N l₀} {S : MarkedWires.Shape}
    {F : JointPlan.Frame S (2 * f.π.a) d} {width A : ℝ} {σ : ℕ → ℝ} {t₀ : ℕ}
    {L : F.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
      width r.window.lambda₀ σ t₀}
    (g : Y.Displays F width σ) (hp : L.ProductCaps) (hr : L.RayBounds A)
    (h : Y.g.Readings (Register.retained u r.round) r.window.toBand S (2 * f.π.a) d R₀ t₀
      width r.window.lambda₀ σ)
    (hL : L.HasCentres (Register.retained u r.round).k (Register.retained u r.round).depth
      r.window.toBand R₀) :
    (F.withDistances L.distance).Samples (Register.schedule u r.round).scale
      width r.window.lambda₀ r.window.toBand (Register.retained u r.round).k
      (Register.retained u r.round).depth R₀ t₀ Y.L.toFilter :=
  (g.measured hp hr h).samples hL

end PhysicalLayer

end
end SectionConjecture.LogBound.CatalogueLevels
