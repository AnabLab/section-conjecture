import SectionConjecture.LogBound.SeedEstimates.PlanHits
import SectionConjecture.LogBound.SeedEstimates.PaidPage
import SectionConjecture.LogBound.SeedEstimates.RequestTable
import SectionConjecture.LogBound.SeedEstimates.LayerPage
import SectionConjecture.LogBound.SeedEstimates.AtLift

/-!
# Transfer all occupied landings of a plan on the same event

Trcal 349–366. The weight bound depends on the original expression,
before the lift, angle, seating and return are chosen.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree
open FlagInterpolation hiding ht Maps
open MarkedWires Filter M5
open scoped LaurentSeries Alphabet Grid

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N₁ : Generators d} {B : Tests N₁}
    {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch}
    {W : ∀ i, LocalScale (Q.engine i).arena} {N : ℕ} {vr : Grid.Rates}

namespace Requests

variable {D : FI} {Y : EmbeddingReturn E.1 → PointComparison D}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ D}
    (p : Plan (Plan.evaluations E.1) D Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s)

set_option maxHeartbeats 400000 in
/-- The exact landing at the chosen slot suffices. Every label on
the measured page comes with the original two angular hits. -/
theorem page_at_landings (rep : Q.Represents W) (G : GridInputs.Layer Q N vr)
    (wide : ∀ a, (at_code.{z,v} (B := B) p h a).2.fee < N)
    (b : CentralBand) {ε : ℝ} (he : 0 < ε) :
    let req := requests.{z,v} (B := B) p h
    let ass := fun a => at_code.{z,v} (B := B) p h a
    ∀ᶠ i in Q.Z.U.toFilter,
      let k := ((sch.scale i ^ 2 : ℕ) : ℝ)
      let band := b.preimage (sch.scale i)
      0 ≤ k ∧ Real.exp (-k/4) ≤ 1/8 ∧
      √(Nat.card (p.tree.recipe.shape (fun a => LeafSeat.shape (p.tree.input a).1)).J : ℝ) *
        (4 * Real.exp (-k/4)) ≤ ε/32 * √(Real.log k) ∧
      ∀ {A : Type} {R : p.tree.Code → ℕ → Type} (ℓ : PrescribedBranch ℂ)
        (w : A → ∀ a (K : Region), R a K.len → EmbeddingReturn E.1)
        (pick : ∀ a, R a band.len) (C' κ : ℝ)
        (Pt : (Q.engine i).arena (Band.regionWire (b.band (sch.scale i)) D).X),
      let seats := allocation p (band := fun _ => band) (fun a _ => pick a)
      let g := fun ν a K j => (ass a).1.atReturn ℓ (atLanding (w ν a K j))
      let page := fun a => (seats a).page i
      AdmitsAt p.tree.recipe page b (sch.scale i) D
        (fun j => W i (j, -j)) g ℓ C' (ε / 2) κ Pt →
      (∀ ν a, let y := w ν a band (pick a)
        ((ass a).2.atArcs ((req a).arcsAt ℓ y)).Home ℓ
          ((ass a).1.direct ℓ (atLanding y)) ((ass a).1.direct ℓ (atLanding y))) →
      AdmitsAt p.tree.recipe page b (sch.scale i) D
        (Vec.line G.W i 0) g ℓ C' ε κ Pt ∧
      ∀ ν a θ, let x := g ν a band (pick a) (swirl (ℓ.S true) θ) (rootAngle ℓ θ)
        x.Regular ∧ x.B.L < N := by
  intro req ass
  filter_upwards [page_spec_on_layer (n := fun a => (p.tree.input a).1)
    (I := fun a => FI.of (frameAt p a)) p.tree.recipe b D ε rep G he,
    Q.Z.grows.eventually (RootedSweep.eventually_afford
      (Nat.card (p.tree.recipe.shape (fun a => LeafSeat.shape (p.tree.input a).1)).J) he)]
    with i changeSheet hk
  intro k band
  rw [show (Q.Z.fuel i).k = k from Q.height i] at hk
  refine ⟨hk.1, hk.2.1, hk.2.2, ?_⟩
  intro A R ℓ w pick C' κ Pt seats g page raw home
  have fits (ν : A) (a : p.tree.Code) (θ : Spin) :
      let x := g ν a band (pick a) (swirl (ℓ.S true) θ) (rootAngle ℓ θ)
      x.Regular ∧ x.B.L < N := by
    let y := w ν a band (pick a)
    have width := ((ass a).2.bright_at ((req a).arcsAt ℓ y)).1.width.trans_lt (wide a)
    exact ⟨(home ν a).regular θ, ((home ν a).diagonal_angles width).2.1 θ⟩
  have line : Vec.line G.W i 0 = fun j => G.sheet i (j, -j) := by
    funext j
    simp only [Vec.line, GridInputs.Layer.sheet, zero_sub]
  rw [line]
  obtain ⟨φ, y, hy, pin⟩ := raw
  exact ⟨⟨φ, y, fun ν => changeSheet R seats (g ν) ℓ C' φ y (fits ν) (hy ν), pin⟩, fits⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
