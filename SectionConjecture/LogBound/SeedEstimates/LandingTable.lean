import SectionConjecture.LogBound.SeedEstimates.LandingNote
import SectionConjecture.LogBound.SeedEstimates.RequestTable

/-!
# A single chart at each code on the displaced table

All choices of labels and phases are made after fixing the ordinary
table and a common cost for the actual plan. At each occurrence the
label of a displaced lift is shared across its whole request list.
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

universe z v u' v'

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}
    {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s}

namespace Requests

variable {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (T : Type) [Field T], (E.1.A →+* T) → ModuleFlag T⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s)

variable {A : ℕ → Type} {R : p.tree.Code → ℕ → Type} (ℓ : ℕ → PrescribedBranch ℂ)
    (w : ∀ i, A i → ∀ c (K : Region), R c K.len → EmbeddingReturn E.1)
    {band : ℕ → Region} (pick : ∀ c i, R c (band i).len)

/-- The table and common cost precede the stage, reference, centre and lift.
The original reference may have been built with no labels. -/
theorem landing_table :
    let q := requests.{z,v} p h
    let seats := allocation p (band := band) pick
    let land := fun i (ν : A i) x K j => atLanding (w i ν x K j)
    let g := table p h ℓ land (fun x => (at_code.{z,v} p h x).1)
    ∃ Q : ℕ, ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ x j, ((q x).ask j).Data u measured pk L)
      {C : Type v'} (π : C → S.Pick) (c : C) {D : p.tree.Code → Type u'}
      (z : ∀ x j, LandingChart (a x j).lift (π c) (D x)),
      let ref := fun x => (q x).run (a x)
      let leaf := fun x => (at_code.{z,v} p h x).2.landed (fun j => (z x j).data)
      let node := fun x => (ref x).node x
      (∀ x, (leaf x).ν = diagonalNode (ref x).ν ((at_code.{z,v} p h x).2.centreGrading (a x) (z x))) ∧
      ∀ (hj : ∀ x, ixOf (node x).J = ☆((p.tree.input x).1)) (i : ★ℕ)
        {β : ★ℝ} {b : ★Arena} {k : ℕ} (_o : OrientationData S.k β b k),
      Limited S.C → 2 * ((k + 3 : ℕ) : ★ℝ) ≤ S.C →
      (∀ x (ν : ★(A i)), ∃ l : D x, ∀ j,
        ☆((M5.ReturnSlot.mk ⬡((a x j).i) ⬡((a x j).family) ⬡((z x j).step l)
          ⬡((z x j).a l) ⬡((z x j).b l)).read =
          (((q x).ask j).slotAt (atLanding ⬡(☆(w i ν x (band i) (pick x i))))).read)) →
      ∀ (ok : β ∈ Set.Icc S.b₀ S.b₁) (Φ : p.tree.Code → NodeFrames S C)
        (Z : p.tree.Code → CentreMatrix S C) (ph : ★Spin → S.Phase β),
      (∀ x, Z x c (node x).Y = (at_code.{z,v} p h x).2.centreGrading (a x) (z x)) →
      (∀ θ, (ph θ).s = ☆(swirl ((ℓ i).S true) θ) ∧
        (ph θ).sector = ☆(M5.phase (ℓ i) (M5.rootAngle (ℓ i) θ)) ∧
        (ph θ).turn = ☆(M5.turn (ℓ i) (M5.rootAngle (ℓ i) θ))) →
      (∀ x θ, HEq (Φ x c (node x).Y (node x).G (node x).E (ph θ).s)
        ((leaf x).flag () (ph θ).s)) →
      ∀ x (t : ★(A i) × ★Spin), ∃ d,
        NoteAt π (diagonalNode (node x) (Z x c (node x).Y))
          (fun y => Φ x y (node x).Y (node x).G (node x).E) k Q c ok (ph t.2)
          (placed (hj x) (seats x) i ☆(M5.flagsAt g ℓ i ⬡(t.1) ⬡(t.2))) d := by
  intro q seats land g
  let Q := Finset.univ.sup fun x => (q x).exponent
  have le (x) : (q x).exponent ≤ Q :=
    Finset.le_sup (f := fun x => (q x).exponent) (Finset.mem_univ x)
  have all := Filter.eventually_all.mpr fun x =>
    Emission.note_landing g ℓ (fun i ν => w i ν x (band i) (pick x i)) (seats x)
      (at_code.{z,v} p h x).2 (assigned_at p h ℓ land (band := band) pick x) x (le x)
  refine ⟨Q, ?_⟩
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a C π c D z ref leaf node
  refine ⟨fun x => (at_code.{z,v} p h x).2.over_reference (a x) (z x), ?_⟩
  intro hj i β b k o lim depth chart ok Φ Z ph hz labels flag x t
  obtain ⟨l, hit⟩ := chart x t.1
  obtain ⟨hs, sector, turn⟩ := labels t.2
  have node_eq : (leaf x).node x = diagonalNode (node x) (Z x c (node x).Y) := by
    rw [hz x]
    exact congrArg (fun ν : FuelNode S Unit => ({ ν with tag := x } : FuelNode S p.tree.Code))
      ((at_code.{z,v} p h x).2.over_reference (a x) (z x))
  exact ⟨1, ‡all x (a x) π c (z x) l _ node_eq (hj x) i t.1 hit t.2 (ph t.2) hs sector turn o lim depth
    ok (fun y => Φ x y (node x).Y (node x).G (node x).E) (flag x t.2)⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
