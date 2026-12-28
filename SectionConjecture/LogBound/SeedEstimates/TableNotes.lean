import SectionConjecture.LogBound.SeedEstimates.AssignedNote
import SectionConjecture.LogBound.SeedEstimates.RequestTable

/-!
# The requested notes on one ordered table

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

universe z v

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

/-- Read every occupied seat, using identity change of basis in the
given frame. This is the note test in `M5.seated_spins`. -/
theorem table_notes :
    let q := requests.{z,v} p h
    let seats := allocation p (band := band) pick
    let g := table p h ℓ w (fun x => (at_code.{z,v} p h x).1)
    ∃ Q : ℕ, ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ x j, ((q x).ask j).Data u measured pk L) (c : Ctr),
      let leaf := fun x => (q x).run (a x)
      let node := fun x => (leaf x).node x
      ∀ (hj : ∀ x, ixOf (node x).J = ☆((p.tree.input x).1)) (i : ★ℕ)
        {β : ★ℝ} {b : ★Arena} {k : ℕ} (_o : OrientationData S.k β b k),
      Limited S.C → 2 * ((k + 3 : ℕ) : ★ℝ) ≤ S.C → (∀ c, Nonempty (L c)) →
      (∀ x (ν : ★(A i)), ∃ l : L c, ∀ j,
        ☆((M5.ReturnSlot.mk ⬡((a x j).i) ⬡((a x j).family) ⬡((a x j).chart.step c l)
          ⬡((a x j).chart.a c l) ⬡((a x j).chart.b c l)).read =
          (((q x).ask j).slotAt ⬡(☆(w i ν x (band i) (pick x i)))).read)) →
      ∀ (ok : β ∈ Set.Icc S.b₀ S.b₁) (Φ : ∀ x, LeafFrame Ctr (node x)) (ph : ★Spin → S.Phase β),
      (∀ θ, (ph θ).s = ☆(swirl ((ℓ i).S true) θ) ∧
        (ph θ).sector = ☆(M5.phase (ℓ i) (M5.rootAngle (ℓ i) θ)) ∧
        (ph θ).turn = ☆(M5.turn (ℓ i) (M5.rootAngle (ℓ i) θ))) →
      (∀ x θ, Φ x c (ph θ).s = (leaf x).flag c (ph θ).s) →
      ∀ x (t : ★(A i) × ★Spin), ∃ d,
        NoteAt pk (node x) (Φ x) k Q c ok (ph t.2)
          (placed (hj x) (seats x) i ☆(M5.flagsAt g ℓ i ⬡(t.1) ⬡(t.2))) d := by
  intro q seats g
  let Q := Finset.univ.sup fun x => (q x).exponent
  have le (x) : (q x).exponent ≤ Q :=
    Finset.le_sup (f := fun x => (q x).exponent) (Finset.mem_univ x)
  have all := Filter.eventually_all.mpr fun x =>
    Emission.note_at g ℓ (fun i ν => w i ν x (band i) (pick x i)) (seats x)
      (assigned_at p h ℓ w (band := band) pick x) (requested_notes p h x) x (le x)
  refine ⟨Q, ?_⟩
  eventually M =>
  intro _ _ _ S u measured Ctr pk L a c leaf node hj i β b k o lim depth live
    chart ok Φ ph labels flag x t
  obtain ⟨l, hit⟩ := chart x t.1
  obtain ⟨hs, sector, turn⟩ := labels t.2
  exact ⟨1, ‡all x (a x) c l (hj x) i t.1 hit t.2 (ph t.2) hs sector turn o lim depth live
    ok (Φ x) (flag x t.2)⟩

end Requests
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
