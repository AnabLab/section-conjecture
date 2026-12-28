import SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
import SectionConjecture.LogBound.OperandLetters.FibreTable

/-!
# Full frame representatives at every embedding

Trmark 193–220, trchoice 235–246. Use a single order on the common lifts
and the given correspondence to the arc lifts. Number frames at the
original points. Change the embedding only after numbering the frames.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds TorusCharts TorusCharts.LevelMarkings
open OperandLetters

variable {S E K L : Type} [CommRing S] [CommRing E] [Algebra S E] [Nontrivial E]
  [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E]
  [Field K] [IsAlgClosed K] [Field L] (P : LiftPairing (S := S) E K)
  {h d : ℕ} {A : Type} [Fintype A] {k : ℝ}
  {J : Request h d → A → Type} [∀ ν a, Fintype (J ν a)]
  (F : ∀ ν a, J ν a → Type) [∀ ν a j, CommRing (F ν a j)]
  [∀ ν a j, Algebra E (F ν a j)] [∀ ν a j, Module.Free E (F ν a j)]
  [∀ ν a j, Module.Finite E (F ν a j)] [∀ ν a j, Nontrivial (F ν a j)]
  [∀ ν a j, Algebra.Etale E (F ν a j)]
  (five : Request h d → A → Five) (delay : ℕ → ℕ) (hk : 1 < k)
  (i : ℕ) (ν : Request h d) (a : A)

attribute [local instance] fibreFintype fibreNonempty

/-- The list has the degree of the actual common cover. -/
def fullTable : FibreTable h d A :=
  FibreTable.ofCovers E F five ⟨Module.finrank S E, degree_pos (P.common i)⟩

local notation "tbl" => P.fullTable F five i

omit [∀ ν a j, Algebra.Etale E (F ν a j)] in
/-- Read the multiplicity per lift before fixing a place. -/
theorem full_count (m : ℕ) (t : Test) (alt : Request h d → A) :
    (((tbl).terms delay hk).marks m ν (alt ν) : ℕ) =
      Plant.Readings.count (P.Γ i) (fun μ _ => (tbl).copies delay hk μ (alt μ)) (ν, t) :=
  (tbl).marks delay hk (Γ := P.Γ i) (Sol.card (A := E) (P.common i)).symm alt m (ν, t)

/-- Number each frame on the original cover. The common and arc points
have different fibres, but the pairing fixes their first index. -/
def fullFrames (u : P.Γ i → E →+* K) (x : P.Γ i) :
    Fin ((tbl).copies delay hk ν a) ≃ Frames (F ν a) (u x) :=
  ((tbl).order delay hk ν a (Equiv.refl (P.Γ i)) (fun y => Frames (F ν a) (u y))
    (fun y => LevelMarkings.card (F ν a) (u y))).frame x

/-- Changing the embedding maps each section of each frame algebra.
The initial choice of frame at a name does not depend on the place. -/
def sendFrames (u : P.Γ i → E →+* K) (x : P.Γ i) (v : K →+* L) :
    Fin ((tbl).copies delay hk ν a) ≃ Frames (F ν a) (v.comp (u x)) :=
  (P.fullFrames F five delay hk i ν a u x).trans
    (Equiv.piCongrRight fun _ => liftsAt (u x) v)

omit [Algebra.Etale S E] in
/-- The position is unchanged when evaluating the frame in the receiving field. -/
theorem sendFrames_apply (u : P.Γ i → E →+* K) (x : P.Γ i) (v : K →+* L)
    (b : Fin ((tbl).copies delay hk ν a)) (j : J ν a) (z : F ν a j) :
    P.sendFrames F five delay hk i ν a u x v b j z =
      v (P.fullFrames F five delay hk i ν a u x b j z) := rfl

omit [Algebra.Etale S E] in
/-- Two alternatives and two embeddings can be tested in either order.
Give the lift and the position first. Both readings of every vertex
are forced, with the paired lift on the arc side. -/
theorem paired_frames (x : P.Γ i) :
    let c := fun y : P.Γ i => y.toRingHom
    let e := fun y : P.Γ i => (P.pair i y).toRingHom
    ∀ a : A, ∀ b : Fin ((tbl).copies delay hk ν a),
      ∃ (f : Frames (F ν a) (c x)) (g : Frames (F ν a) (e x)),
        ∀ (v : K →+* L) (j : J ν a) (z : F ν a j),
          P.sendFrames F five delay hk i ν a c x v b j z = v (f j z) ∧
          P.sendFrames F five delay hk i ν a e x v b j z = v (g j z) := by
  intro c e a b
  exact ⟨P.fullFrames F five delay hk i ν a c x b, P.fullFrames F five delay hk i ν a e x b,
    fun _ _ _ => ⟨rfl, rfl⟩⟩

end
end SectionConjecture.LogBound.JointPlan.Centres.LiftPairing
