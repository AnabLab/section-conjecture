import OAI.AlgebraicGeometry.ZilberPink.Availability.Measurement.Relabeling
import OAI.AlgebraicGeometry.ZilberPink.Availability.FractionRat

/-!
# One sampling pattern across the moving circle

In the addendum's moving system, take all subquotients before
specialization. A dyadic numerator need not be injective or
surjective on the finite band. Include a hot or cold input as
appropriate and use the graph instead. All the inputs remain
visible in the product. Only one pair of charts is chosen,
independently of the points and the markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds
open Nonstandard Grid Wire Wire.Register ValuedLattice

variable [M : World] [Arith M] [BandRules M] {ρ : ★ℝ} {a : ★ Arena} {t : Temp}
    {A B C D : Wire} {L : Type}

/-- The same subquotient reads the prescribed product of sources for
all labels. In applications a label includes the point and its lift. -/
def Reads (b : RegisterModel ρ a t) (x : L → A.Register a) (X : L → b.Obj B) : Prop :=
  ∃ p : DropSpec A B, ∀ l, Live ρ t (x l) ∧ residue p (b.obj (x l)) = X l

namespace Reads

variable {b : RegisterModel ρ a t} {x : L → A.Register a} {y : L → C.Register a}
    {X : L → b.Obj B} {Y : L → b.Obj D}

/-- An exact representative is read by the identity quotient. -/
theorem single {Z : L → b.Obj A} (h : ∀ l, b.Rep (x l) (Z l)) : Reads b x Z := by
  refine ⟨.ofSurj (.id _) (Hom.bij_id _).surj, fun l => ⟨(h l).live, ?_⟩⟩
  rw [residue_ofSurj, push_id]
  exact (h l).2

/-- Choose both charts once, before evaluating at a label. -/
theorem pattern (h : Reads b x X) :
    ∃ p : Grid.Pattern A B, ∀ l, b.Rep (p.eval (x l)) (X l) := by
  obtain ⟨d, r⟩ := h
  obtain ⟨p, w⟩ := d.pattern
  refine ⟨p, fun l => ?_⟩
  rw [← (r l).2]
  exact w (b.rep_obj (r l).1)

/-- Flatten two successive subquotients by a pushout. -/
theorem post (h : Reads b x X) (d : DropSpec B C) :
    Reads b x (fun l => residue d (X l)) := by
  obtain ⟨p, r⟩ := h
  obtain ⟨q, eq⟩ := residue_compose p d
  refine ⟨q, fun l => ⟨(r l).1, ?_⟩⟩
  rw [eq, (r l).2]

/-- Combine the two lists at the same label. -/
theorem pack (h : Reads b x X) (k : Reads b y Y) :
    Reads b (fun l => (x l).pack (y l)) (fun l => prod (X l) (Y l)) := by
  obtain ⟨p, r⟩ := h
  obtain ⟨q, s⟩ := k
  refine ⟨p.prod q, fun l => ?_⟩
  have m := (b.rep_obj (r l).1).pack (b.rep_obj (s l).1)
  refine ⟨m.live, ?_⟩
  rw [m.2, residue_prod, (r l).2, (s l).2]

/-- Adding the cold register makes the row surjective. -/
theorem image (h : Reads b x X) (f : Hom B C) :
    Reads b (fun l => (x l).pack (cold a t C)) (fun l => push f (X l)) := by
  have k := (h.pack (single (fun _ => b.rep_cold C))).post (.row f)
  simpa only [residue_row, sup_bot_eq] using k

/-- Adding the hot register makes the column injective. -/
theorem preimage (h : Reads b x X) (f : Hom C B) :
    Reads b (fun l => (hot a t C).pack (x l)) (fun l => pull f (X l)) := by
  have k := ((single (fun _ => b.rep_hot C)).pack h).post (.col f)
  simpa only [residue_col, top_inf_eq] using k

/-- Rewrite the measured values without changing the sources. -/
theorem congr (h : Reads b x X) {Z : L → b.Obj B} (eq : ∀ l, X l = Z l) : Reads b x Z :=
  (funext eq : X = Z) ▸ h

section Measurement

variable {k β : ★ℝ} {m v : ℕ} {N : ℕ → ℕ} {K : Band}
    {b : RegisterModel (sLog k) a t} {d : Measure k β v N b.toValuedLattice}
    {i j : Type} [Fintype i] [DecidableEq i] [FrameIx i]
    [Fintype j] [DecidableEq j] [FrameIx j]
    {U : L → Case i} {V : L → Case j}
    {G : L → GL i (★ℚ_[2])} {H : L → GL j (★ℚ_[2])}

/-- Both inputs are at the same visitor. Stitch their two bands
only after forming the product of their sources. -/
theorem sum (wide : Valid k K) (u : ∀ l, (U l).Good k) (w : ∀ l, (V l).Good k)
    (g : ∀ l, Both Limited (G l)) (h : ∀ l, Both Limited (H l))
    (p : Reads b x (fun l => untwist (G l) (d.run K (U l))))
    (q : Reads b y (fun l => untwist (H l) (d.run K (V l)))) :
    Reads b (fun l => (x l).pack (y l))
      (fun l => untwist (glSum (G l, H l)) (d.run K ((U l).sum (V l)))) := by
  have r := (p.pack q).post (.ofSurj (K.merge (ixOf i) (ixOf j)) (Band.merge_bij ..).surj)
  refine r.congr (fun l => ?_)
  rw [residue_ofSurj, d.sum wide (u l) (w l), untwist_pair (g l) (h l)]
  rfl

variable {f : L → Matrix j i ℚ} {r : Matrix j i (★ℚ_[2])}

/-- One fixed matrix on the dyadic reference wires. The rational
matrix in actual coordinates may vary with the phase. -/
theorem into (wide : Wide k (N m) K) (u : ∀ l, (U l).Costs k m)
    (w : ∀ l, (V l).Costs k m) (g : ∀ l, Both Limited (G l))
    (h : ∀ l, Both Limited (H l)) (bound : MaxEntry Limited r)
    (sq : ∀ l, (f l).map (Rat.castHom _) * (G l).val = (H l).val * r)
    (sub : ∀ l, (U l).Into k β (V l) ((f l).map (Rat.castHom _)))
    (q : Reads b y (fun l => untwist (H l) (d.run K (V l)))) :
    Reads b (fun l => (hot a t (K.line i)).pack (y l))
      (fun l => untwist (G l) (d.run K (U l))) := by
  refine (q.preimage (K.pMap (numerator r))).congr (fun l => ?_)
  rw [← d.into_rat wide (u l) (w l) (sub l),
    untwist_square_pull (g l) (h l) (max_rat _) bound (sq l)]
  rfl

/-- The quotient uses the cold input on the target wires. -/
theorem onto (wide : Wide k (N m) K) (u : ∀ l, (U l).Costs k m)
    (w : ∀ l, (V l).Costs k m) (g : ∀ l, Both Limited (G l))
    (h : ∀ l, Both Limited (H l)) (bound : MaxEntry Limited r)
    (sq : ∀ l, (f l).map (Rat.castHom _) * (G l).val = (H l).val * r)
    (sub : ∀ l, (U l).Onto k β (V l) ((f l).map (Rat.castHom _)))
    (p : Reads b x (fun l => untwist (G l) (d.run K (U l)))) :
    Reads b (fun l => (x l).pack (cold a t (K.line j)))
      (fun l => untwist (H l) (d.run K (V l))) := by
  refine (p.image (K.pMap (numerator r))).congr (fun l => ?_)
  rw [← d.onto_rat wide (u l) (w l) (sub l),
    untwist_square_push (g l) (h l) (max_rat _) bound (sq l)]
  rfl

end Measurement

end Reads
end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed
