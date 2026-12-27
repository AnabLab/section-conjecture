import SectionConjecture.LogBound.TorusCharts.LevelMarkings
import SectionConjecture.LogBound.OperandLetters.FinitePlans
import SectionConjecture.LogBound.BoundaryCosts.PaidMarkings

/-!
# A single fibre degree before taking a replica

Trmark 193–220 and trchoice 235–246. Register the total number of lifts
and marked sheets. Recover the number per lift from that very entry,
without looking at a successful embedding. The degree can depend on
the alternative and on the arithmetic level.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.OperandLetters

noncomputable section

open Filter TorusCharts OAI.NumberTheory.Transcendence PeriodBounds

variable {h d : ℕ} {A : Type} [Fintype A] {k : ℝ}

/-- A joint degree for the full frame assignment, before window repetition. -/
structure FibreTable (h d : ℕ) (A : Type) where
  five : Request h d → A → Five
  lifts : ℕ+
  degree : Request h d → A → ℕ+

namespace FibreTable

variable (B : FibreTable h d A) (delay : ℕ → ℕ) (hk : 1 < k) (ν : Request h d) (a : A)

/-- The two template operands are the same at every replica. -/
def prescription : Prescriptions h d A :=
  ⟨B.five, B.lifts, fun _ => B.degree⟩

/-- Actual terms sent to the packet. -/
def terms := (B.prescription.instructions delay).terms hk

/-- Read the second degree at any replica from the original table. -/
theorem recover (m : ℕ) :
    ((B.terms delay hk).marks m ν a : ℕ) / (B.lifts : ℕ) = B.degree ν a :=
  Nat.mul_div_cancel_left _ B.lifts.pos

/-- No success or choice of embedding occurs in the multiplicity. -/
def copies : ℕ+ :=
  ⟨((B.terms delay hk).marks 0 ν a : ℕ) / (B.lifts : ℕ), by
    rw [B.recover]; exact (B.degree ν a).pos⟩

theorem copies_eq : B.copies delay hk ν a = B.degree ν a :=
  Subtype.ext (B.recover delay hk ν a 0)

variable {Γ : Type} [Fintype Γ] (hl : (B.lifts : ℕ) = Fintype.card Γ)
  (alt : Request h d → A)

include hl in
/-- The one degree supplies the complete count in all five readings,
including the separate enumeration at H. -/
theorem marks (m : ℕ) (c : Request h d × Test) :
    ((B.terms delay hk).marks m c.1 (alt c.1) : ℕ) =
      Plant.Readings.count Γ (fun i _ => B.copies delay hk i (alt i)) c := by
  change (B.lifts : ℕ) * (B.degree c.1 (alt c.1) : ℕ) =
    Fintype.card Γ * (B.copies delay hk c.1 (alt c.1) : ℕ)
  rw [hl, copies_eq]

/-- A calculation on the unrepeated fibre. The indexing of the lifts
may be prescribed separately at each embedding. -/
def order {X : Type} (e : Γ ≃ X) (M : X → Type)
    (card : ∀ x, Nat.card (M x) = B.degree ν a) : MarkingOrder Γ M :=
  MarkingOrder.of_card e (B.copies delay hk ν a) (by rw [copies_eq]; exact card)

variable [Nonempty Γ]

include hl in
theorem order_marks {X : Type} (e : Γ ≃ X) (M : X → Type)
    (card : ∀ x, Nat.card (M x) = B.degree ν a) (m : ℕ) :
    (B.order delay hk ν a e M card).marks = (B.terms delay hk).marks m ν a := by
  apply Subtype.ext
  change Fintype.card Γ * (B.copies delay hk ν a : ℕ) = (B.lifts : ℕ) * (B.degree ν a : ℕ)
  rw [hl, copies_eq]

end FibreTable

namespace FibreTable


variable {E : Type} [CommRing E] [Nontrivial E]
  {J : Request h d → A → Type} [∀ ν a, Fintype (J ν a)]
  (F : ∀ ν a, J ν a → Type) [∀ ν a j, CommRing (F ν a j)]
  [∀ ν a j, Algebra E (F ν a j)] [∀ ν a j, Module.Free E (F ν a j)]
  [∀ ν a j, Module.Finite E (F ν a j)] [∀ ν a j, Nontrivial (F ν a j)]
  (five : Request h d → A → Five) (lifts : ℕ+)

/-- One choice for the entire packet, before taking either embedding.
The vertex systems may differ between alternatives. -/
def ofCovers (E : Type) [CommRing E] [Nontrivial E]
    {J : Request h d → A → Type} [∀ ν a, Fintype (J ν a)]
    (F : ∀ ν a, J ν a → Type) [∀ ν a j, CommRing (F ν a j)]
    [∀ ν a j, Algebra E (F ν a j)] [∀ ν a j, Module.Free E (F ν a j)]
    [∀ ν a j, Module.Finite E (F ν a j)] [∀ ν a j, Nontrivial (F ν a j)]
    (five : Request h d → A → Five) (lifts : ℕ+) : FibreTable h d A where
  five := five
  lifts := lifts
  degree ν a := ⟨∏ j, Module.finrank E (F ν a j), Finset.prod_pos fun j _ =>
    (Module.finrank_pos_iff_of_free E (F ν a j)).mpr inferInstance⟩

variable [∀ ν a j, Algebra.Etale E (F ν a j)] (delay : ℕ → ℕ) (hk : 1 < k)
  {Γ : Type} [Fintype Γ] [Nonempty Γ] (hl : (lifts : ℕ) = Fintype.card Γ)
  (ν : Request h d) (a : A) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  {X : Type} (u : X → (E →+* Ω)) (e : Γ ≃ X)

local notation "tbl" => ofCovers E F five lifts

include hl in
/-- At any embedding the physical list uses the issued marking count.
The projection to lifts uses the given representatives, even when the
bijections on the frames themselves differ. -/
theorem at_fibre (m : ℕ) :
    let r := LevelMarkings.list (F ν a) u e
    r.c = (tbl).copies delay hk ν a ∧
    (r.marks : ℕ) = ((tbl).terms delay hk).marks m ν a ∧
    ∀ i : Fin r.marks, (r.marked i).1 = e (r.lift i) := by
  intro r
  refine ⟨((tbl).copies_eq delay hk ν a).symm, ?_, fun _ => rfl⟩
  change Fintype.card Γ * (r.c : ℕ) = (lifts : ℕ) * ((tbl).degree ν a : ℕ)
  rw [hl]
  rfl

end FibreTable

end
end SectionConjecture.LogBound.OperandLetters
