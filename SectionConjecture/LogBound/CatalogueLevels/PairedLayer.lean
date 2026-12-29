import SectionConjecture.LogBound.CatalogueLevels.RealizedGeometry
import SectionConjecture.LogBound.JointPlan.Centres.PairedDisplays

/-!
# The paired frame at a retained pair

Trsync 112–131, trmark 119–160, trrank 268–287. Use the full
representatives and one fixed pair of diagrams at all retained
labels. A successful geometric calculation for every representative
at a fixed ready mode gives the displays before the ordinary products
and numerical distance bounds are selected.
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

local instance pairedLayerSpaceLaws : OriginalSpaceLaws := OriginalSpaceLaws.holds
local instance pairedLayerDigit : Digit := ⟨2, Nat.prime_two⟩

variable {a : RowAssembly.Lists r E D B t d R} {place : Reverse.Place p}
  {ha : r.Affine} {hc : a.Costs place} {z : Construction.Regime} {sel : ℕ → ℕ → ℕ → ℕ}
  (u : ((RowAssembly.Lists.design ha hc z).plan.experiments sel).s.Schedule)

open PeriodBounds
local instance pairedLayerArena : Arena.Facts := Arena.Facts.holds

attribute [local instance] JointPlan.Frame.finite JointPlan.Frame.metric

open PassiveWindows ProductDisks

namespace PhysicalLayer

open JointPlan.Centres Groups MarkedWires

variable {u} {N l₀ R₀ : ℕ} (Y : PhysicalLayer u N l₀)
  {W I X O : FI} {band : CentralBand}
  (common arc : WireSide W (2 * f.π.a) d R₀ band)
  {S₀ E₀ K : Type} [CommRing S₀] [CommRing E₀] [Algebra S₀ E₀]
  [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Module.Free S₀ E₀] [Module.Finite S₀ E₀] [Algebra.Etale S₀ E₀] [Nontrivial E₀]
  (P : LiftPairing (S := S₀) E₀ K) (v : ℕ → K →+* ℂ)
  (energy C : ℝ) (n : ℕ)
  (T : ∀ i, P.Γ i → Option (LiftMatrices W I X O (2 * f.π.a) d R₀))
  (distances : ∀ i, P.Γ i → MeasuredFlags.Reference (2 * f.π.a) d → ℝ)
  {a₁ s₁ : ℝ} {ready : ℕ → ℚ → ℚ → ℕ → Prop}
  (q : (Register.retained u r.round).RetainedPair r.window.toBand Y.L ready a₁ s₁)

/-- Both flag displays on the layer at the selected exponents. A
single successful mode suffices for the full set of geometric lifts.
The other modes remain available for the marked arithmetic tests. -/
theorem paired_displays (hN : band.radius + 1 ≤ N)
    (hr : Module.finrank ℤ common.source.read.ker = Module.finrank ℤ arc.source.read.ker)
    (mode : ℕ)
    (ht : ∀ᶠ i in Y.L.toFilter, ready i (q.α i) (q.σ i) mode → ∀ x,
      P.success common arc v energy (Register.schedule u r.round).scale
        (Register.retained u r.round).k (fun i => (q.σ i : ℝ)) C n T i x) :
    Y.Displays (P.pairedFrame common arc v energy (Register.schedule u r.round).scale
      (Register.retained u r.round).k (fun i => (q.σ i : ℝ)) C n T distances)
      band.width (fun i => (q.σ i : ℝ)) := by
  have hg := (Register.retained u r.round).increasing.tendsto_atTop.mono_left Y.free
  have hit := (ht.and (q.modes mode)).mono fun i hi => hi.1 hi.2
  obtain ⟨hfit, hloss, hd, hc, ha, hord, hcost⟩ :=
    P.pairedFrame_displays common arc v energy (Register.schedule u r.round).scale
      (Register.retained u r.round).k (fun i => (q.σ i : ℝ)) C n T distances
      hg (Eventually.of_forall (Register.square u r.round))
      (B := r.window.toBand) (α := fun i => (q.α i : ℝ)) (Eventually.of_forall q.admits)
      hr hit r.window.lambda₀
  exact ⟨hfit, hloss, ⟨band.radius, hN, hd, hc, ha⟩, hord, hcost⟩

/-- It suffices to provide pointwise geometric witnesses at a ready
mode. The frame uses the same witness at every request, including
the active and dormant readings of both centres. -/
theorem displays_of_lifts (hN : band.radius + 1 ≤ N)
    (hr : Module.finrank ℤ common.source.read.ker = Module.finrank ℤ arc.source.read.ker)
    (test : ∀ i, P.Γ i → LiftMatrices W I X O (2 * f.π.a) d R₀ → Prop) (mode : ℕ)
    (ht : ∀ᶠ i in Y.L.toFilter, ready i (q.α i) (q.σ i) mode → ∀ x, ∃ z,
      P.available common arc v energy (Register.schedule u r.round).scale
        (Register.retained u r.round).k (fun i => (q.σ i : ℝ)) C n test i x z) :
    ∃ T : ∀ i, P.Γ i → Option (LiftMatrices W I X O (2 * f.π.a) d R₀),
      (∀ i x z, T i x = some z → test i x z) ∧
      ∀ D : ∀ i, P.Γ i → MeasuredFlags.Reference (2 * f.π.a) d → ℝ,
        Y.Displays (P.pairedFrame common arc v energy (Register.schedule u r.round).scale
          (Register.retained u r.round).k (fun i => (q.σ i : ℝ)) C n T D)
          band.width (fun i => (q.σ i : ℝ)) := by
  let T := P.selectMatrices common arc v energy (Register.schedule u r.round).scale
    (Register.retained u r.round).k (fun i => (q.σ i : ℝ)) C n test
  refine ⟨T, ?_, ?_⟩
  · intro i x z hz
    exact (P.selectMatrices_spec common arc v energy (Register.schedule u r.round).scale
      (Register.retained u r.round).k (fun i => (q.σ i : ℝ)) C n test hz).2.2
  · intro D
    apply Y.paired_displays common arc P v energy C n T D q hN hr mode
    filter_upwards [ht] with i hi hi' x
    exact (P.selectMatrices_success common arc v energy (Register.schedule u r.round).scale
      (Register.retained u r.round).k (fun i => (q.σ i : ℝ)) C n test i x).mpr (hi hi' x)

end PhysicalLayer
end
end SectionConjecture.LogBound.CatalogueLevels
