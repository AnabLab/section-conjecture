import SectionConjecture.LogBound.SeedEstimates.RequestFold
import SectionConjecture.LogBound.SeedEstimates.SlotEquality

/-!
# The ordered smooth state of one composite fuel occurrence

The ordinary function is fixed by the request list before choosing
a world. Each factor keeps its slot, even when two slots ask for the
same detector. The unit takes no slots. All the arguments that
confirm the geometric interpretation use one lift and phase.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid PadCalculus
open scoped LaurentSeries

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d E : Subtype P}
    [Tangent.Current] {N : Generators d} {B : Tests N}

/-- The primitive sample in the ordered frame of the requested pair. -/
abbrev PairRequest.frame (q : PairRequest B E) := FI.of (q.n.α × q.n.α)

theorem PairRequest.frame_eq (q : PairRequest B E) : q.frame = q.input.n := by
  rw [q.input_eq]

namespace Requests

variable {s t : Input E.1.A (EmbeddingReturn E.1)}

/-- The samples of all the primitive requests, before any product is taken. -/
abbrev Samples (q : Requests.{z,v} B E s) := ∀ j, Smooth (q.ask j).frame.α

/-- Evaluate the ordinary operation in the original frame of this fuel input.
The proof handles the actual supplied samples at the specified return. -/
structure Emission (q : Requests.{z,v} B E s) where
  play : q.Samples → Smooth s.n.α
  correct :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ i, (q.ask i).Data u measured pk L)
      (c : Ctr) (l : L c) {β : ★ℝ} (h : S.Phase β) (y : ★(q.Samples)),
      (∀ i, (a i).leaf.RealizesAt c l h (n := (q.ask i).frame) ☆(y i)) →
      (q.run a).RealizesAt c l h (n := s.n) ☆(play y)

namespace Emission

omit [Tangent.Current] in
private theorem cast_note {m n : FI} (e : m = n) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}
      {Ctr : Type z} {L : Ctr → Type v} {a : LeafData S Ctr L}
      {c : Ctr} {l : L c} {β : ★ℝ} {h : S.Phase β} (y : ★(Smooth m.α)),
      a.RealizesAt c l h (n := m) y →
      a.RealizesAt c l h (n := n) ☆(show Smooth n.α from e ▸ y) := by
  subst n
  eventually M =>
  intro _ _ S Ctr L a c l β h y hy
  apply hy.congr
  transfer
  rfl

def pair (q : PairRequest B E) : (Requests.pair.{z,v} q).Emission where
  play y := q.frame_eq ▸ y ()
  correct := by
    eventually M =>
    intro _ _ _ S u measured Ctr pk L a c l β h y read
    apply (‡(cast_note q.frame_eq) _ (read ())).congr
    transfer +merge
    rfl

def unit (B : Tests N) (E : Subtype P) : (Requests.unit.{z,v} B E).Emission where
  play _ := Smooth.unit Unit
  correct := by
    eventually M =>
    intro _ _ _ S u measured Ctr pk L a c l β h y read
    apply (‡LeafData.RealizesAt.unit c l h).congr
    transfer +merge
    rfl

def dual {q : Requests.{z,v} B E s} (p : q.Emission) : q.dual.Emission where
  play y := (p.play y).dual
  correct := by
    eventually M =>
    intro _ _ _ S u measured Ctr pk L a c l β h y read
    have r := ‡p.correct a c l h y read
    apply (‡(LeafData.RealizesAt.dual (n := s.n)) r).congr
    transfer +merge
    rfl

private theorem left_slots {q : Requests.{z,v} B E s} {r : Requests.{z,v} B E t} :
    ∀ᵂ M, ∀ y : ★((q.tensor r).Samples),
      let yl : ★(q.Samples) := ☆(fun i => y (.inl i))
      ∀ i : q.Slot, ☆(y (.inl i)) = ☆(yl i) := by
  have one (i : q.Slot) : ∀ᵂ M, ∀ y : ★((q.tensor r).Samples),
      let yl : ★(q.Samples) := ☆(fun j => y (.inl j))
      ☆(y (.inl i)) = ☆(yl i) := by
    eventually M =>
    intro y yl
    dsimp only [yl]
    transfer +merge
    rfl
  have all := Filter.eventually_all.mpr one
  eventually M =>
  intro y _ i
  exact ‡all i y

private theorem right_slots {q : Requests.{z,v} B E s} {r : Requests.{z,v} B E t} :
    ∀ᵂ M, ∀ y : ★((q.tensor r).Samples),
      let yr : ★(r.Samples) := ☆(fun i => y (.inr i))
      ∀ i : r.Slot, ☆(y (.inr i)) = ☆(yr i) := by
  have one (i : r.Slot) : ∀ᵂ M, ∀ y : ★((q.tensor r).Samples),
      let yr : ★(r.Samples) := ☆(fun j => y (.inr j))
      ☆(y (.inr i)) = ☆(yr i) := by
    eventually M =>
    intro y yr
    dsimp only [yr]
    transfer +merge
    rfl
  have all := Filter.eventually_all.mpr one
  eventually M =>
  intro y _ i
  exact ‡all i y

def tensor {q : Requests.{z,v} B E s} {r : Requests.{z,v} B E t}
    (p : q.Emission) (v : r.Emission) : (q.tensor r).Emission where
  play y := (p.play fun i => y (.inl i)).tensor (v.play fun i => y (.inr i))
  correct := by
    eventually M =>
    intro _ _ _ S u measured Ctr pk L a c l β h y read
    let yl : ★(q.Samples) := ☆(fun i => y (.inl i))
    let yr : ★(r.Samples) := ☆(fun i => y (.inr i))
    have left := ‡p.correct (fun i => a (.inl i)) c l h yl (fun i =>
      (read (.inl i)).congr (‡(left_slots (q := q) (r := r)) y i))
    have right := ‡v.correct (fun i => a (.inr i)) c l h yr (fun i =>
      (read (.inr i)).congr (‡(right_slots (q := q) (r := r)) y i))
    apply (‡(LeafData.RealizesAt.tensor (n := s.n) (n' := t.n)) left right).congr
    dsimp only [yl, yr]
    transfer +merge
    rfl

/-- Change only the frame name in a sampled reading. -/
alias rename_frame := cast_note

/-- Read the original left block of a tensor sample. -/
alias tensor_left := left_slots

/-- Read the original right block of a tensor sample. -/
alias tensor_right := right_slots

end Emission

/-- Keep the ordered constructors for subsequent comparisons on the
same expression, including the sweep of the primitive presentations. -/
inductive Assembly : ∀ {s : Input E.1.A (EmbeddingReturn E.1)} (q : Requests.{z,v} B E s),
    q.Emission → Type _ where
  | pair (q : PairRequest B E) : Assembly _ (Emission.pair q)
  | unit : Assembly _ (Emission.unit B E)
  | dual {s : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s} {a : q.Emission} :
      Assembly q a → Assembly _ a.dual
  | tensor {s t : Input E.1.A (EmbeddingReturn E.1)} {q : Requests.{z,v} B E s} {r : Requests.{z,v} B E t}
      {a : q.Emission} {b : r.Emission} : Assembly q a → Assembly r b → Assembly _ (a.tensor b)

/-- The chosen assembly of each actual code, in the order of its derivation. -/
def at_code {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (A : Type) [Field A], (E.1.A →+* A) → ModuleFlag A⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ s ∈ p.inputs, admissible d B.selection E s) (c : p.tree.Code) :
    Σ a : (requests.{z,v} p h c).Emission, Assembly _ a :=
  induct_code (fun _ q => Σ a : q.Emission, Assembly _ a)
    (fun q => ⟨_, .pair q⟩) ⟨_, .unit⟩
    (fun _ _ a => ⟨_, .dual a.2⟩) (fun _ _ _ _ a b => ⟨_, .tensor a.2 b.2⟩) p h c

end Requests

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
