import SectionConjecture.LogBound.CatalogueLevels.RetainedCentres
import SectionConjecture.LogBound.JointPlan.Centres.SelectedBlocks
import SectionConjecture.LogBound.JointPlan.Centres.SelectedPairs

/-!
# The nominated frame at the issued radius

Trrank 293–360 and trmark 7–63. Use the selected nomination both
for the two geometric centres and for the two ordered long blocks.
Keep the original radius of the band when measuring the products.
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

local instance nominatedLayerSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance nominatedLayerDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance nominatedLayerArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

open JointPlan.Centres Groups MarkedWires

open ProbeProducts

variable {u} {N l₀ R₀ : ℕ} (Y : PhysicalLayer u N l₀)

/-- Simultaneous conclusions on the same layer, with no change of
radius between displaying the blocks and measuring the products. -/
structure NominatedFrame {Z : Systems} (F : JointPlan.Frame Z.shape (2 * f.π.a) d)
    (radius : ℕ) (width : ℝ) (σ : ℕ → ℝ) (R₀ : ℕ) (left right : ∀ i, F.Γ i → LongBlocks Z) : Prop where
  law : ∀ i x, F.law.weight i x = (Fintype.card (F.Γ i) : ℝ)⁻¹
  room : radius + 1 ≤ N
  ranged : F.Ranged radius Y.L
  display : Y.Displays F width σ
  full : ∀ᶠ i in Y.L.toFilter, F.good i = Set.univ
  reads : ∀ᶠ i in Y.L.toFilter, ∀ x ∈ F.good i,
    (left i x).Reads (F.mainFlags i x) ∧ (right i x).Reads (F.arcFlags i x)
  centres : ∀ t₀ (L : F.LayerDistances (ThermalSamples.input u Y.V Y.free) Y.g
    width r.window.lambda₀ σ t₀), L.HasCentres (Register.retained u r.round).k
      (Register.retained u r.round).depth r.window.toBand R₀

variable {W I X O : FI} {band : CentralBand}
  (common arc : WireSide W (2 * f.π.a) d R₀ band)
  {S₀ E₀ K : Type} [CommRing S₀] [CommRing E₀] [Algebra S₀ E₀]
  [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Module.Free S₀ E₀] [Module.Finite S₀ E₀] [Algebra.Etale S₀ E₀] [Nontrivial E₀]
  (P : LiftPairing (S := S₀) E₀ K) (v : ℕ → K →+* ℂ)
  (energy C : ℝ) (n : ℕ)
  (T : ∀ i, P.Γ i → Option (LiftMatrices W I X O (2 * f.π.a) d R₀))
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)

local notation "ret₀" => Register.retained u r.round
local notation "sch₀" => Register.schedule u r.round
local notation "slope" => fun i => (q.σ i : ℝ)

variable {H : Ranks.Hodge (2 * f.π.a) d R₀}
  {extra : ∀ i, P.Γ i → (z : LiftMatrices W I X O (2 * f.π.a) d R₀) →
    z.Nomination common arc r.window.toBand energy ((Register.schedule u r.round).scale i)
      ((Register.retained u r.round).k i) → Type*}
  (pick : ∀ i x z, T i x = some z →
    P.SelectedCentres common arc r.window.toBand energy
      (Register.schedule u r.round).scale (Register.retained u r.round).k T extra H i x z)

set_option maxHeartbeats 400000 in
/-- Solve for the two integral shifts on the selected table. Every
profile uses the very centres whose raw blocks enter the reading.
The shifts work on all lifts and precede the choice of distances. -/
theorem nominated_frame (hN : band.radius + 1 ≤ N)
    (hr : Module.finrank ℤ common.source.read.ker = Module.finrank ℤ arc.source.read.ker)
    (hd : 0 < d) (hR : d < R₀)
    (ha : ∀ i, (arc.polynomial ((sch₀).scale i)).c = 0)
    (ht : ∀ᶠ i in Y.L.toFilter, ∀ x, P.success common arc v energy (sch₀).scale (ret₀).k slope C n T i x)
    (cuts : ∀ᶠ i in Y.L.toFilter, ∃ (mc : common.Cut) (ma : arc.Cut), ∀ x z, T i x = some z →
      mc.Covers z.common.moving ∧ ma.Covers z.arc.moving) :
    let F := P.pairedFrame common arc v energy (sch₀).scale (ret₀).k slope C n T (fun _ _ _ => 0)
    let A := P.selectedBlocks common arc r.window.toBand energy (sch₀).scale (ret₀).k T extra pick
    Y.NominatedFrame (Z := Restriction.systems W (2 * f.π.a) d R₀ I X O) F
      band.radius band.width slope R₀ (fun i x => (A i x).1) (fun i x => (A i x).2) := by
  intro F A
  have hg := (Register.retained u r.round).increasing.tendsto_atTop.mono_left Y.free
  have hdsp := P.pairedFrame_displays common arc v energy (sch₀).scale (ret₀).k slope C n T (fun _ _ _ => 0)
      hg (Eventually.of_forall (Register.square u r.round))
      (B := r.window.toBand) (α := fun i => (q.α i : ℝ)) (Eventually.of_forall q.admits)
      hr ht r.window.lambda₀
  have range : F.Ranged band.radius Y.L := hdsp.2.2.1.toRanged
  refine ⟨fun _ _ => rfl, hN, range, ?_, ?_, ?_, ?_⟩
  · exact ⟨hdsp.1, hdsp.2.1, ⟨band.radius, hN, hdsp.2.2.1, hdsp.2.2.2.1, hdsp.2.2.2.2.1⟩,
      hdsp.2.2.2.2.2.1, hdsp.2.2.2.2.2.2⟩
  · filter_upwards [ht] with i hi
    exact Set.eq_univ_of_forall fun x =>
      (P.mem_pairedFrame_good common arc v energy (sch₀).scale (ret₀).k slope C n T
        (fun _ _ _ => 0) i x).mpr (hi x)
  · exact Eventually.of_forall (P.selectedBlocks_reads common arc r.window.toBand energy
      (sch₀).scale (ret₀).k T extra pick v slope C n (fun _ _ _ => 0))
  · obtain ⟨m, m', pairs⟩ := P.selected_pairs common arc r.window.toBand energy
      (sch₀).scale (ret₀).k T extra pick v slope C n ha cuts
    intro t₀ L
    let e := P.pairedPresentations common arc energy v (sch₀).scale (ret₀).k slope C n T
      L.distance ha m m'
    exact L.hasCentres_of_pairs (ret₀).k (ret₀).depth hd hR range H e (pairs L.distance).1
      (pairs L.distance).2

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
