import SectionConjecture.LogBound.SeedEstimates.WalkAssembly
import SectionConjecture.LogBound.SeedEstimates.MarkedOccurrence

/-!
# Read the marked grading and all original slots at one displacement

Take one point in the compact window on the final desk. Each detector
retains the order of the reference. The chart at the point works for
every return with this landing, simultaneously over the whole tree.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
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

theorem charts_at (W : Set E.1.Mark) (hW : IsCompact W) :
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
        ∀ x j (v : ★(EmbeddingReturn E.1)), ☆(v.y = y.y) →
          ☆((M5.ReturnSlot.mk ⬡((ref x j).i) ⬡((z' x j).family) ⬡((z' x j).step ())
            ⬡((z' x j).a ()) ⬡((z' x j).b ())).read =
              (((q x).ask j).slotAt (atLanding v)).read) := by
  intro q
  have slots := Filter.eventually_all.mpr fun x =>
    Filter.eventually_all.mpr fun j => PairRequest.with_mark.{z,v} ((q x).ask j) W hW
  have marked := Filter.eventually_all.mpr fun x =>
    Assembly.marked.{z,v,0} (at_code.{z,v} p h x).2
  have walks := Filter.eventually_all.mpr fun x =>
    Assembly.walk_landed.{z,v,0} (at_code.{z,v} p h x).2
  eventually M =>
  intro _ _ _ S _ u measured w a π paid y hy ref
  choose t mt act st using fun x j => ‡slots x j (a x j) π paid y hy
  exact ⟨t, fun x => ‡marked x (ref x) (t x) y (mt x),
    fun x z hz => ‡walks x (fun j => (t x j).data) y z (fun j => act x j z hz), st⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
