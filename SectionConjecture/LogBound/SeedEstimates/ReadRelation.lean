import SectionConjecture.LogBound.SeedEstimates.CirclePattern

/-!
# Keeping the finite relation while reading a diagram

Trmark 298–318 and 372–378, basischange 70–105. The same pair of end
elements can be compared on the issued and the observed diagram. At a
composition the intermediate element is quantified out, with no need to
identify two choices of pushout.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Nonstandard Grid Wire Wire.Register ValuedLattice

variable [M : World] [Arith M] [BandRules M] {ρ : ★ℝ} {a : ★ Arena} {t : Temp}
    {A B C D : Wire} {L : Type}

/-- A reading whose subquotient has a prescribed relation on the two ends. -/
def ReadsAlong (b : RegisterModel ρ a t) (R : A.E → B.E → Prop)
    (x : L → A.Register a) (X : L → b.Obj B) : Prop :=
  ∃ p : DropSpec A B, (∀ u v, R u v ↔ p.q u = p.i v) ∧
    ∀ l, Live ρ t (x l) ∧ residue p (b.obj (x l)) = X l

namespace ReadsAlong

variable {b : RegisterModel ρ a t} {x : L → A.Register a} {X : L → b.Obj B}
    {R : A.E → B.E → Prop}

theorem single {Z : L → b.Obj A} (h : ∀ l, b.Rep (x l) (Z l)) :
    ReadsAlong b Eq x Z := by
  refine ⟨.ofSurj (.id _) (Hom.bij_id _).surj, ?_, fun l => ⟨(h l).live, ?_⟩⟩
  · intro u v
    simp [DropSpec.ofSurj]
  · rw [residue_ofSurj, push_id]
    exact (h l).2

/-- The existential in the composite relation is precisely the witness in
the exact square used for the calculation of the residue. -/
theorem post (h : ReadsAlong b R x X) (d : DropSpec B C) :
    ReadsAlong b (fun u w => ∃ v, R u v ∧ d.q v = d.i w) x
      (fun l => residue d (X l)) := by
  obtain ⟨p, hp, read⟩ := h
  obtain ⟨P, f, g, hf, hg, sq⟩ := Hom.pushout p.inj d.surj
  refine ⟨⟨P, f.comp p.q, g.comp d.i, hf.comp p.surj, hg.comp d.inj⟩, ?_, ?_⟩
  · intro u w
    simp only [hp, Hom.comp_apply, sq (p.q u) (d.i w)]
    exact exists_congr fun v => and_congr eq_comm Iff.rfl
  · intro l
    refine ⟨(read l).1, ?_⟩
    dsimp only
    rw [← (read l).2]
    simp only [residue, pull_comp, push_comp, beck sq]

theorem pack {y : L → C.Register a} {Y : L → b.Obj D} {S : C.E → D.E → Prop}
    (h : ReadsAlong b R x X) (k : ReadsAlong b S y Y) :
    ReadsAlong b (A := A.prod C) (B := B.prod D)
      (fun u v => R (Hom.fst _ _ u) (Hom.fst _ _ v) ∧ S (Hom.snd _ _ u) (Hom.snd _ _ v))
      (fun l => (x l).pack (y l)) (fun l => prod (X l) (Y l)) := by
  obtain ⟨p, hp, r⟩ := h
  obtain ⟨q, hq, s⟩ := k
  refine ⟨p.prod q, ?_, fun l => ?_⟩
  · intro u v
    obtain ⟨x₁, x₂, rfl⟩ := Wire.surjective_pair u
    obtain ⟨y₁, y₂, rfl⟩ := Wire.surjective_pair v
    simp [DropSpec.prod, hp, hq]
  · have m := (b.rep_obj (r l).1).pack (b.rep_obj (s l).1)
    refine ⟨m.live, ?_⟩
    dsimp only
    rw [m.2, residue_prod, (r l).2, (s l).2]

theorem congr {T : A.E → B.E → Prop} {Z : L → b.Obj B} (h : ReadsAlong b R x X)
    (hr : ∀ u v, R u v ↔ T u v) (hx : ∀ l, X l = Z l) : ReadsAlong b T x Z := by
  rw [← funext hx, ← show R = T from funext fun u => funext fun v => propext (hr u v)]
  exact h

/-- Relabel a constant anchor inside its presentation. A change of chart on
an internal vertex then needs no change of the actual anchor register. -/
private theorem anchor (u : Hom A A) (hu : u.Surj)
    (z : A.Register a) (Z : b.Obj A) (rep : b.Rep z Z) (fixed : push u Z = Z) :
    ReadsAlong b (fun x y => u x = y) (fun _ : L => z) (fun _ => Z) := by
  refine ⟨.ofSurj u hu, ?_, fun _ => ⟨rep.live, ?_⟩⟩
  · intro x y
    simp [DropSpec.ofSurj]
  · change residue (.ofSurj u hu) (b.obj z) = Z
    rw [residue_ofSurj, rep.2, fixed]

/-- The cold anchor is a summand of the row of the quotient map. -/
theorem image (h : ReadsAlong b R x X) (f : Hom B C) (c : Hom C C) (hc : c.Surj) :
    ReadsAlong b (A := A.prod C) (B := C)
      (fun u w => ∃ v, R (Hom.fst _ _ u) v ∧ f v + c (Hom.snd _ _ u) = w)
      (fun l => (x l).pack (cold a t C)) (fun l => push f (X l)) := by
  have k := (h.pack (anchor c hc _ _ (b.rep_cold C) (push_bot _))).post (.row f)
  refine k.congr (fun u w => ?_) (fun l => by rw [residue_row, sup_bot_eq])
  constructor
  · rintro ⟨v, hv, eq⟩
    obtain ⟨y, z, rfl⟩ := Wire.surjective_pair v
    simp only [Hom.fst_pair, Hom.snd_pair] at hv
    exact ⟨y, hv.1, by
      rw [hv.2]
      simpa [DropSpec.row, DropSpec.ofSurj] using eq⟩
  · rintro ⟨v, hv, eq⟩
    exact ⟨pair v (c (Hom.snd _ _ u)), by simp [hv], by simp [DropSpec.row, DropSpec.ofSurj, eq]⟩

/-- The hot anchor is the first component of the graph of the column map. -/
theorem preimage (h : ReadsAlong b R x X) (f : Hom C B) (c : Hom C C) (hc : c.Surj) :
    ReadsAlong b (A := C.prod A) (B := C)
      (fun u w => c (Hom.fst _ _ u) = w ∧ R (Hom.snd _ _ u) (f w))
      (fun l => (hot a t C).pack (x l)) (fun l => pull f (X l)) := by
  have k := ((anchor c hc _ _ (b.rep_hot C) (push_top hc)).pack h).post (.col f)
  refine k.congr (fun u w => ?_) (fun l => by rw [residue_col, top_inf_eq])
  simp [DropSpec.col, DropSpec.ofInj]

end ReadsAlong
end SectionConjecture.LogBound.SeedEstimates.CircleSeed
