import SectionConjecture.LogBound.SeedEstimates.TicketSlots

/-!
# Original coordinates of the issued table

The coordinate equivalence in a ticket table commutes with every phase
assignment. Testing at two values separates coordinates, including on
wires which are repeated in the table. This identifies the observed chart
without any choice of another permutation.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open HodgeState Matrix RootedSweep
open scoped Grid Alphabet

private theorem phase_on_band {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    (b : TensorBand) [e : DecidableEq b.n] [f : Fintype b.n]
    (w : Wire ⟨Groups.FI.of b.n, b.R⟩ ℓ σ) (u : w.Letters)
    (c : ∀ X : Type, X → Circle) (h : ∀ x, w.phase x = c w.A x) :
    ∀ x, (wireOnBand b w u).1.phase x = c _ x := by
  cases Subsingleton.elim b.I.dec e
  cases Subsingleton.elim b.I.fin f
  exact h

namespace TicketTable

variable {B : Type}
    {ι : B → Type} [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {R : B → ℕ → Type} {n N bound : ℕ}
    {F : ∀ b, FrameCover (ι b) N bound} {p : Plan R n}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (r : TicketTable F p ℓ σ)


private theorem slots_phase (c : ∀ X : Type, X → Circle) (z : B × Fin n)
    (x : (r.rows z).A) : c _ (r.slots.choose z x) = c _ x := by
  let W := fun b g h => (r.wire b g h).W
  let hw := fun b g h => (r.wire b g h).scale
  let phase := fun b g h => c (r.wire b g h).A
  have read := r.slots.choose_spec.choose_spec ℓ σ rfl W hw phase
  have test : ∀ w : B × Fin n, ∀ y,
      ((r.reread ℓ σ rfl W hw phase).rows w).phase y = c _ y := by
    intro w
    let t := r.reread ℓ σ rfl W hw phase
    let b := t.wire w.1 (p.bin w) ⟨w.2, rfl⟩
    let a := (t.point w.1 (p.bin w) ⟨w.2, rfl⟩).rows
    exact phase_on_band (band ι p w) (LetterTable.write b a) (LetterTable.letters b a)
      c (fun _ => rfl)
  rw [← read] at test
  exact test z x

/-- The slots preserve each original coordinate, even on a passive axis. -/
theorem slots_heq (z : B × Fin n) (x : (r.rows z).A) :
    r.slots.choose z x ≍ x := by
  classical
  let a : Circle := 1
  let b : Circle := Circle.exp Real.pi
  have ne : a ≠ b := by
    intro he
    have hn := congrArg (fun t : Circle => (t : ℂ)) he
    simp only [a, b, Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I] at hn
    norm_num at hn
  by_contra h
  have e := r.slots_phase (fun _ y => if y ≍ x then b else a) z x
  exact ne (by simpa only [ite_eq_right h, ite_eq_left (HEq.refl x)] using e)

variable [Fintype B] {k J ε : ℝ} {v : Moving ι k J ε} {Y : Type}

variable (t : TicketTable F v.p v.ℓ v.σ) (written : v.r = t.rows)

/-- Changing the presentation of the family leaves the issued slot unchanged. -/
theorem coord_heq (z : B × Fin v.N) (x : (v.r z).A) :
    t.coord written z x ≍ x := by
  let h := congrArg (fun f : Family ι v.p v.ℓ v.σ => (f z).A) written
  exact (t.slots_heq z (cast h x)).trans (cast_heq h x)

private theorem same_value {X X' Y : Type} {f : X ↪ Y} {g : X' ↪ Y}
    {x : X} {y : X'} (h : f ≍ g) (e : x ≍ y) : f x = g y := by
  cases e
  cases h
  rfl

/-- The embeddings on the issued occurrences suffice for the entire table.
A repeated bin has just one specified placement. -/
def onChart_of_heq (q : v.Chart Y) (wire : ∀ b g h, (t.wire b g h).A ↪ Y)
    (active : ∀ b g h a, wire b g h ((t.wire b g h).axis a) = q.axis a)
    (atSlot : ∀ z, q.wire z ≍ wire z.1 (v.p.bin z) ⟨z.2, rfl⟩) :
    t.OnChart written q where
  wire := wire
  active := active
  same z x := same_value (atSlot z) (t.coord_heq written z x).symm

/-- Every repeated occurrence uses the two axes of the same occupied wire. -/
theorem coord_axis (z : B × Fin v.N) (a : Bool) :
    t.coord written z ((v.r z).axis a) = (t.wire z.1 (v.p.bin z) ⟨z.2, rfl⟩).axis a := by
  cases v
  dsimp only at t written
  subst written
  exact t.slots.choose_spec.choose z a

private theorem place_cast {X X' Y : Type} (h : X = X') (f : X' ↪ Y) :
    (Equiv.cast h).toEmbedding.trans f ≍ f := by
  cases h
  rfl

/-- A shared port on the issued family determines one chart on the
actual ticket table. This also applies to an empty family of slots. -/
theorem shared_chart (q : v.Chart Y) {X : Type} (port : X ↪ Y)
    (common : ∀ z, q.wire z ≍ port) :
    Nonempty (t.OnChart written q) := by
  have get (b) (g : Bin v.R b) (h : Occupied v.p b g) :
      ∃ f : (t.wire b g h).A ↪ Y, f ≍ port ∧ ∀ a, f ((t.wire b g h).axis a) = q.axis a := by
    obtain ⟨j, rfl⟩ := h
    let z := (b, j)
    have e := type_eq_of_heq (t.coord_heq written z ((v.r z).axis true))
    refine ⟨(Equiv.cast e).toEmbedding.trans (q.wire z),
      (place_cast e (q.wire z)).trans (common z), fun a => ?_⟩
    refine Eq.trans (congrArg (q.wire z) ?_) (q.active z a)
    refine eq_of_heq ((cast_heq e _).trans ?_)
    exact (heq_of_eq (t.coord_axis written z a).symm).trans
      (t.coord_heq written z ((v.r z).axis a))
  choose wire same active using get
  exact ⟨t.onChart_of_heq written q wire active fun z =>
    (common z).trans (same z.1 (v.p.bin z) ⟨z.2, rfl⟩).symm⟩

end TicketTable
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
end
