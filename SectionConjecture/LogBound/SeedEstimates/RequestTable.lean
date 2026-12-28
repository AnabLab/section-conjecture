import SectionConjecture.LogBound.SeedEstimates.AssignedSample

/-!
# The ordered table before the choice of labels

Use one block per fuel occurrence. A grade gives one displaced
return of the final desk. Every slot of the expression is sampled
on that return. The grade sets and return table are parameters.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree
open FlagInterpolation hiding ht Maps
open scoped LaurentSeries

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}

namespace Requests

variable {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s)

/-- The ambient type of a block is the ordered composite frame. -/
abbrev frameAt (c : p.tree.Code) := (p.tree.input c).2.n.α

variable {A : ℕ → Type} {R : p.tree.Code → ℕ → Type} (ℓ : ℕ → PrescribedBranch ℂ)
    (w : ∀ i, A i → ∀ c (K : Region), R c K.len → EmbeddingReturn E.1)
    {band : ℕ → Region} (pick : ∀ c i, R c (band i).len)

/-- Copy the frame prescribed by the expression at each occurrence. -/
def allocation : Allocation p.tree (fun c => FI.of (frameAt p c)) R band :=
  fun c => ⟨c, (p.tree_input_index c).symm, pick c⟩

/-- Read each ordered product at its assigned displaced return. -/
def table (e : ∀ c, (requests.{z,v} p h c).Emission)
    (i : ℕ) (ν : A i) (c : p.tree.Code) (K : Region) (j : R c K.len) :
    ℂ → ℝ → Smooth (frameAt p c) :=
  (e c).atReturn (ℓ i) (w i ν c K j)

/-- The assignment at every grade follows by evaluation. -/
theorem assigned_at (c : p.tree.Code) :
    Emission.Assigned (table p h ℓ w (fun x => (at_code.{z,v} p h x).1)) ℓ
      (fun i ν => w i ν c (band i) (pick c i)) (allocation p (band := band) pick c)
      (at_code.{z,v} p h c).1 := by
  intro _ _ _ _
  rfl

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
