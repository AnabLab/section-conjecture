import SectionConjecture.LogBound.JointPlan.Centres.DigitIngress
import SectionConjecture.LogBound.NominatedFrames.View

/-!
# Nominated frames of the finite read graph

For #2720, trmark 7–31. The arithmetic action on the adjusted lattice
and the two output blocks first give an untwisted comparison. A common
Tate unit preserves this entire graph. Reading its two components then
identifies the literal restriction with the nominated view.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open MarkedWires FlagChanges ShortTranslations PadicSchanuel

namespace NominatedFrames

variable {Z : Systems} {K : Region} {S : Polylogarithm.Shape} {A L : Type}
    [AddCommGroup A] [Field L] {Y : A} {y : S.Q → Lˣ} {h d : ℕ} {J : Type}

/-- The raw correspondence and the two block actions determine the view. -/
theorem view_of_actions (E : Z.duplicate.α ≃ J × S.Pin) (U V : Ingress Z K h d)
    (r a : Chart Z K h S Y y) (raw : Carries (a.raw r) V.allowed U.allowed)
    (poly : ∀ x, V.poly x = (r.frame a).act d (U.poly (raw.restrict x)))
    (coeff : ∀ x, V.coeff x =
      TorusActions.copies S E r.torus a.torus (U.coeff (raw.restrict x))) :
    V = view E U r a := by
  rcases V with ⟨W, P, C, hp⟩
  have hw : W = allowed U r a := AddSubgroup.ext fun x => (raw x).symm
  subst W
  have hP : P = (view E U r a).poly := by
    ext x : 1
    exact poly x
  have hC : C = (view E U r a).coeff := by
    ext x : 1
    exact coeff x
  subst P C
  rfl

end NominatedFrames

namespace JointPlan.Centres.Restriction.Basis

variable {W : FI} {h d R : ℕ} {u : Restriction W h d R}
    (b : u.Basis) (K : Region)

/-- The joint graph before reading either projection in its new frame. -/
def readsAt (x : Columns W.α K) (y : Columns (Request h d ⊕ Coeff h d R) K) : Prop :=
  ∃ hx : x ∈ b.allowed K, b.jointRead K ⟨x, hx⟩ = y

private theorem scale_read {x : Columns W.α K} {y : Columns (Request h d ⊕ Coeff h d R) K}
    (c : Word K) (hy : b.readsAt K x y) : b.readsAt K (c • x) (c • y) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective c
  rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  obtain ⟨hx, rfl⟩ := hy
  refine ⟨(b.allowed K).zsmul_mem hx z, ?_⟩
  change (fun j => (b.coords K).symm (z • (⟨x, hx⟩ : b.allowed K)) (.inr j)) = _
  rw [map_zsmul]
  rfl

/-- The Tate factor acts on the whole graph. In particular its inverse
acts on the allowed subgroup without choosing lifts of either output. -/
theorem twist_read (c : (Word K)ˣ) (x : Columns W.α K)
    (y : Columns (Request h d ⊕ Coeff h d R) K) :
    b.readsAt K (c.val • x) (c.val • y) ↔ b.readsAt K x y := by
  refine ⟨fun hy => ?_, b.scale_read K c.val⟩
  have eq := b.scale_read K c.inv hy
  rwa [smul_smul, smul_smul, c.inv_val, one_smul, one_smul] at eq

variable (t : u.Basis) {I X O : FI} {J : Type} {S : Polylogarithm.Shape}
    {A L : Type} [AddCommGroup A] [Field L] {Y : A} {y : S.Q → Lˣ}

open NominatedFrames

private theorem read_back (f e : AddAut (Columns W.α K))
    (g : Columns (Request h d ⊕ Coeff h d R) K → Columns (Request h d ⊕ Coeff h d R) K)
    (hg : Function.Surjective g) (back : ∀ x, e (f x) = x)
    (graph : ∀ x z, t.readsAt K (e x) (g z) ↔ b.readsAt K x z) :
    ∃ raw : Carries f (t.allowed K) (b.allowed K),
      ∀ x, t.jointRead K x = g (b.jointRead K (raw.restrict x)) := by
  have raw : Carries f (t.allowed K) (b.allowed K) := by
    intro x
    have eq (z) := graph (f x) z
    simp only [back] at eq
    constructor
    · intro hx
      exact ((eq _).mpr ⟨hx, rfl⟩).choose
    · intro hx
      obtain ⟨z, hz⟩ := hg (t.jointRead K ⟨x, hx⟩)
      exact ((eq z).mp ⟨hx, hz.symm⟩).choose
  have read (x : t.allowed K) :
      t.jointRead K x = g (b.jointRead K (raw.restrict x)) := by
    have eq := graph (f x.val) (b.jointRead K (raw.restrict x))
    rw [back] at eq
    exact (eq.mpr ⟨(raw.restrict x).property, rfl⟩).choose_spec
  exact ⟨raw, read⟩

private theorem ingress_blocks (I X O : FI) (F : ShortTranslations.Frame h K.len) :
    ∃ (P : b.allowed K →+ Ranks.Block h d K.len) (C : b.allowed K →+ Columns (Coeff h d R) K)
      (onto : Function.Surjective P),
      b.ingress K I X O F = ⟨b.allowed K, P, C, onto⟩ ∧
      (∀ x, P x = polynomial K F d (fun j => b.jointRead K x (.inl j))) ∧
      (∀ x, C x = (fun j => b.jointRead K x (.inr j))) := by
  let U := b.ingress K I X O F
  exact ⟨U.poly, U.coeff, U.onto, rfl, fun _ => rfl, fun _ => rfl⟩

set_option maxHeartbeats 400000 in
/-- The two readings in an independently chosen pair of polynomial frames. -/
private theorem view_of_joint (E : Coeff h d R ≃ J × S.Pin)
    (r a : Chart (systems W h d R I X O) K h S Y y)
    (F F' : ShortTranslations.Frame h K.len) (raw : Carries (a.raw r) (t.allowed K) (b.allowed K))
    (poly : ∀ x : t.allowed K, polynomial K F' d (fun j => t.jointRead K x (.inl j)) =
      (r.frame a).act d (polynomial K F d (fun j => b.jointRead K (raw.restrict x) (.inl j))))
    (coeff : ∀ x : t.allowed K, (fun j => t.jointRead K x (.inr j)) =
      TorusActions.copies S E r.torus a.torus (fun j => b.jointRead K (raw.restrict x) (.inr j))) :
    t.ingress K I X O F' = view E (b.ingress K I X O F) r a := by
  obtain ⟨P, C, hP, e, ep, ec⟩ := b.ingress_blocks K I X O F
  obtain ⟨Q, B, hQ, f, fp, fc⟩ := t.ingress_blocks K I X O F'
  rw [e, f]
  have hp (x : t.allowed K) : Q x = (r.frame a).act d (P (raw.restrict x)) := by
    rw [fp, ep, poly]
  have hc (x : t.allowed K) :
      B x = TorusActions.copies S E r.torus a.torus (C (raw.restrict x)) := by
    rw [fc, ec, coeff]
  exact view_of_actions (Z := systems W h d R I X O) (K := K) (h := h) (d := d)
    (S := S) (Y := Y) (y := y) E ⟨b.allowed K, P, C, hP⟩ ⟨t.allowed K, Q, B, hQ⟩ r a raw hp hc

private theorem neutral (m : PathCoordinates.Mark h (2 ^ K.len) Y)
    (z : Columns (Request h d) K) :
    polynomial K (m.frame m 1 0) d z = fromMonomial (Word K) h d z :=
  m.unchanged 0 _

set_option maxHeartbeats 400000 in
/-- A comparison of graphs, together with the actions on their two
projections, gives equality of the entire nominated presentation.
The two integral splittings can be chosen independently. -/
theorem view_of_graph (E : Coeff h d R ≃ J × S.Pin)
    (r a : Chart (systems W h d R I X O) K h S Y y)
    (g : Columns (Request h d ⊕ Coeff h d R) K → Columns (Request h d ⊕ Coeff h d R) K)
    (hg : Function.Surjective g)
    (graph : ∀ x z, t.readsAt K (r.raw a x) (g z) ↔ b.readsAt K x z)
    (poly : ∀ z, fromMonomial (Word K) h d (fun j => g z (.inl j)) =
      (r.frame a).act d (fromMonomial (Word K) h d (fun j => z (.inl j))))
    (coeff : ∀ z, (fun j => g z (.inr j)) =
      TorusActions.copies S E r.torus a.torus (fun j => z (.inr j))) :
    t.ingress K I X O (a.path.frame a.path 1 0) =
      view E (b.ingress K I X O (r.path.frame r.path 1 0)) r a := by
  have back (x : Columns W.α K) : r.raw a (a.raw r x) = x := by
    simp only [Chart.raw, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
      AddEquiv.apply_symm_apply]
  obtain ⟨raw, read⟩ := b.read_back K t (a.raw r) (r.raw a) g hg back graph
  refine b.view_of_joint K t E r a _ _ raw ?_ ?_
  · intro x
    rw [neutral, neutral, read]
    exact poly _
  · intro x
    rw [read]
    exact coeff _

end JointPlan.Centres.Restriction.Basis
end SectionConjecture.LogBound
