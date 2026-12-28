import SectionConjecture.LogBound.SeedEstimates.PlanWindows
import SectionConjecture.LogBound.SeedEstimates.LandingReading
import SectionConjecture.LogBound.SeedEstimates.RequestTarget

/-!
# One emission, grading and walk at the displaced mark

All three readings use a single chart before the choice of branch or
angle. The original prescribed branch still determines the logarithm.
The ordinary walk describes its active flag throughout the small disc.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid SeedCategory FlagRealization OrdinaryTree
open scoped LaurentSeries

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s)

namespace Requests

theorem read_at (W : Set E.1.Mark) (hW : IsCompact W) (ℓ : ℕ → PrescribedBranch ℂ) :
    let q := requests.{z,v} p h
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} [Giant S.k] {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {w : ∀ x j, S.Pick → Jump ☆((q x).ask j).X}
      (a : ∀ x j, ((q x).ask j).Reference u measured (w x j)) (π : S.Pick), π ∈ measured →
      ∀ y : ★(EmbeddingReturn E.1), ☆(y.y ∈ W) →
      let ref := fun x j => PairRequest.Reference.atReference.{z,v} (a x j)
      ∃ z' : ∀ x j, WindowChart (ref x j).lift π Unit,
        (∀ x, GradingAt (p.tree.input x).2.shot y
          ((at_code.{z,v} p h x).2.centreGrading (ref x) (z' x))) ∧
        (∀ x z, InSmallDisc (Poly S.k) z →
          WalkAt (n := (p.tree.input x).2.n) (at_code.{z,v} p h x).2.walk y z
            (((at_code.{z,v} p h x).2.landed (fun j => (z' x j).data)).flag () z)) ∧
        ∀ x (v : ★(EmbeddingReturn E.1)), ☆(v.y = y.y) →
          ∀ (i : ★ℕ) (θ : ★Spin) {β : ★ℝ} (σ : S.Phase β),
          σ.s = ☆(swirl ((ℓ i).S true) θ) →
          σ.sector = ☆(M5.phase (ℓ i) (M5.rootAngle (ℓ i) θ)) →
          σ.turn = ☆(M5.turn (ℓ i) (M5.rootAngle (ℓ i) θ)) →
          ((at_code.{z,v} p h x).2.landed (fun j => (z' x j).data)).RealizesAt () () σ
            (n := (p.tree.input x).2.n)
            ☆((at_code.{z,v} p h x).1.direct (ℓ i) (atLanding v) θ) := by
  intro q
  have emit := Filter.eventually_all.mpr fun x =>
    Assembly.realizes_at_landing.{z,v,0} (at_code.{z,v} p h x).2 ℓ
  have charts := charts_at.{z,v} p h W hW
  dsimp only at charts
  eventually M =>
  intro _ _ _ S _ u measured w a π pay y hy ref
  obtain ⟨t, marked, walk, slot⟩ := ‡charts a π pay y hy
  refine ⟨t, marked, walk, ?_⟩
  intro x v same i θ β σ hs sector turn
  exact ‡emit x (ref x) (t x) () v (fun j => slot x j v same) i θ σ hs sector turn

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
