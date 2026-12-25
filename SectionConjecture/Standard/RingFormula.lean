import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.ModelTheory.Algebra.Ring.Basic
import Mathlib.ModelTheory.ElementaryMaps

/-!
# Properties of fields expressed in the language of rings

To transfer a property along an elementary equivalence of fields one has to write it as a sentence
of the language of rings. We avoid writing the sentences: `IsRingFormula P` says that the property
`P F v` of a field `F` and a tuple `v` of its elements is expressed by *some* formula, the same
for all fields, and the lemmas below show that such properties are closed under the logical
operations. So a property is recognized as first-order by following how it is built.
-/

namespace SectionConjecture.Standard

open FirstOrder FirstOrder.Language

attribute [local instance] FirstOrder.Ring.compatibleRingOfRing

variable {α β : Type}

/-- The function `t` of a field and a tuple of its elements is given by a term of the language of
rings, the same for all fields. -/
def IsRingTerm (t : ∀ (F : Type) [Field F], (α → F) → F) : Prop :=
  ∃ s : Language.ring.Term α, ∀ (F : Type) [Field F] (v : α → F), s.realize v = t F v

/-- The property `P` of a field and a tuple of its elements is expressed by a formula of the
language of rings, the same for all fields. -/
def IsRingFormula (P : ∀ (F : Type) [Field F], (α → F) → Prop) : Prop :=
  ∃ φ : Language.ring.Formula α, ∀ (F : Type) [Field F] (v : α → F), φ.Realize v ↔ P F v

/-- The predicate `D` on the elements of a field is expressed by a formula of the language of
rings, the same for all fields. -/
def IsRingPredicate (D : ∀ (F : Type) [Field F], F → Prop) : Prop :=
  IsRingFormula (α := Unit) fun F _ v ↦ D F (v ())

namespace IsRingTerm

variable {s t : ∀ (F : Type) [Field F], (α → F) → F}

theorem var (a : α) : IsRingTerm fun _ _ v ↦ v a := ⟨Term.var a, fun _ _ _ ↦ rfl⟩

theorem zero : IsRingTerm (α := α) fun _ _ _ ↦ 0 := ⟨0, fun _ _ _ ↦ by simp⟩

theorem one : IsRingTerm (α := α) fun _ _ _ ↦ 1 := ⟨1, fun _ _ _ ↦ by simp⟩

theorem add (hs : IsRingTerm s) (ht : IsRingTerm t) :
    IsRingTerm fun F _ v ↦ s F v + t F v := by
  obtain ⟨s', hs⟩ := hs
  obtain ⟨t', ht⟩ := ht
  exact ⟨s' + t', fun F _ v ↦ by simp [hs, ht]⟩

theorem mul (hs : IsRingTerm s) (ht : IsRingTerm t) :
    IsRingTerm fun F _ v ↦ s F v * t F v := by
  obtain ⟨s', hs⟩ := hs
  obtain ⟨t', ht⟩ := ht
  exact ⟨s' * t', fun F _ v ↦ by simp [hs, ht]⟩

theorem neg (hs : IsRingTerm s) : IsRingTerm fun F _ v ↦ -s F v := by
  obtain ⟨s', hs⟩ := hs
  exact ⟨-s', fun F _ v ↦ by simp [hs]⟩

theorem sub (hs : IsRingTerm s) (ht : IsRingTerm t) :
    IsRingTerm fun F _ v ↦ s F v - t F v := by
  simpa only [sub_eq_add_neg] using hs.add ht.neg

theorem pow (hs : IsRingTerm s) (n : ℕ) : IsRingTerm fun F _ v ↦ s F v ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using one
  | succ n ih => simpa only [pow_succ] using ih.mul hs

theorem natCast (n : ℕ) : IsRingTerm (α := α) fun _ _ _ ↦ n := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using zero
  | succ n ih => simpa only [Nat.cast_succ] using ih.add one

theorem sum {ι : Type*} (S : Finset ι) {f : ι → ∀ (F : Type) [Field F], (α → F) → F}
    (hf : ∀ i, IsRingTerm (f i)) : IsRingTerm fun F _ v ↦ ∑ i ∈ S, f i F v := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | insert a S ha ih => simpa only [Finset.sum_insert ha] using (hf a).add ih

end IsRingTerm

namespace IsRingFormula

variable {P Q : ∀ (F : Type) [Field F], (α → F) → Prop}

theorem eq {s t : ∀ (F : Type) [Field F], (α → F) → F} (hs : IsRingTerm s)
    (ht : IsRingTerm t) : IsRingFormula fun F _ v ↦ s F v = t F v := by
  obtain ⟨s', hs⟩ := hs
  obtain ⟨t', ht⟩ := ht
  exact ⟨s'.equal t', fun F _ v ↦ by simp [Formula.realize_equal, hs, ht]⟩

theorem const (p : Prop) : IsRingFormula (α := α) fun _ _ _ ↦ p := by
  by_cases hp : p
  · exact ⟨⊤, fun F _ v ↦ by simp [hp]⟩
  · exact ⟨⊥, fun F _ v ↦ by simp [hp]⟩

theorem imp (hP : IsRingFormula P) (hQ : IsRingFormula Q) :
    IsRingFormula fun F _ v ↦ P F v → Q F v := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ.imp ψ, fun F _ v ↦ by simp [Formula.realize_imp, hφ, hψ]⟩

theorem not (hP : IsRingFormula P) : IsRingFormula fun F _ v ↦ ¬ P F v :=
  hP.imp (const False)

theorem and (hP : IsRingFormula P) (hQ : IsRingFormula Q) :
    IsRingFormula fun F _ v ↦ P F v ∧ Q F v := by
  obtain ⟨φ, hφ⟩ := hP
  obtain ⟨ψ, hψ⟩ := hQ
  exact ⟨φ ⊓ ψ, fun F _ v ↦ by simp [Formula.realize_inf, hφ, hψ]⟩

theorem or (hP : IsRingFormula P) (hQ : IsRingFormula Q) :
    IsRingFormula fun F _ v ↦ P F v ∨ Q F v := by
  simpa only [or_iff_not_imp_left] using hP.not.imp hQ

theorem congr (hP : IsRingFormula P) (h : ∀ (F : Type) [Field F] (v : α → F), P F v ↔ Q F v) :
    IsRingFormula Q := by
  obtain ⟨φ, hφ⟩ := hP
  exact ⟨φ, fun F _ v ↦ (hφ F v).trans (h F v)⟩

/-- Quantification over finite tuples. -/
theorem forall_tuple [Finite β] {R : ∀ (F : Type) [Field F], (α → F) → (β → F) → Prop}
    (h : IsRingFormula (α := α ⊕ β) fun F _ v ↦ R F (fun a ↦ v (.inl a)) (fun b ↦ v (.inr b))) :
    IsRingFormula fun F _ v ↦ ∀ w : β → F, R F v w := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.iAlls β, fun F _ v ↦ by simp [Formula.realize_iAlls, hφ]⟩

theorem exists_tuple [Finite β] {R : ∀ (F : Type) [Field F], (α → F) → (β → F) → Prop}
    (h : IsRingFormula (α := α ⊕ β) fun F _ v ↦ R F (fun a ↦ v (.inl a)) (fun b ↦ v (.inr b))) :
    IsRingFormula fun F _ v ↦ ∃ w : β → F, R F v w := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.iExs β, fun F _ v ↦ by simp [Formula.realize_iExs, hφ]⟩

/-- Quantification over one element. -/
theorem all {R : ∀ (F : Type) [Field F], (α → F) → F → Prop}
    (h : IsRingFormula (α := α ⊕ Unit) fun F _ v ↦ R F (fun a ↦ v (.inl a)) (v (.inr ()))) :
    IsRingFormula fun F _ v ↦ ∀ x : F, R F v x :=
  (forall_tuple (β := Unit) (R := fun F _ v w ↦ R F v (w ())) h).congr fun _ _ _ ↦
    ⟨fun H x ↦ H fun _ ↦ x, fun H w ↦ H (w ())⟩

theorem ex {R : ∀ (F : Type) [Field F], (α → F) → F → Prop}
    (h : IsRingFormula (α := α ⊕ Unit) fun F _ v ↦ R F (fun a ↦ v (.inl a)) (v (.inr ()))) :
    IsRingFormula fun F _ v ↦ ∃ x : F, R F v x :=
  (exists_tuple (β := Unit) (R := fun F _ v w ↦ R F v (w ())) h).congr fun _ _ _ ↦
    ⟨fun ⟨_, hw⟩ ↦ ⟨_, hw⟩, fun ⟨x, hx⟩ ↦ ⟨fun _ ↦ x, hx⟩⟩

/-- Finite conjunctions. -/
theorem forall_finite {ι : Type} [Finite ι] {R : ι → ∀ (F : Type) [Field F], (α → F) → Prop}
    (h : ∀ i, IsRingFormula (R i)) : IsRingFormula fun F _ v ↦ ∀ i, R i F v := by
  choose φ hφ using h
  exact ⟨Formula.iInf φ, fun F _ v ↦ by simp [Formula.realize_iInf, hφ]⟩

/-- Finite disjunctions. -/
theorem exists_finite {ι : Type} [Finite ι] {R : ι → ∀ (F : Type) [Field F], (α → F) → Prop}
    (h : ∀ i, IsRingFormula (R i)) : IsRingFormula fun F _ v ↦ ∃ i, R i F v := by
  choose φ hφ using h
  exact ⟨Formula.iSup φ, fun F _ v ↦ by simp [Formula.realize_iSup, hφ]⟩

/-- Renaming the variables. -/
theorem relabel {R : ∀ (F : Type) [Field F], (β → F) → Prop} (h : IsRingFormula R) (g : β → α) :
    IsRingFormula fun F _ v ↦ R F fun b ↦ v (g b) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.relabel g, fun F _ v ↦ by rw [Formula.realize_relabel, hφ]; rfl⟩

/-- A property of fields expressed by a sentence transfers along elementary equivalences. -/
theorem transfer {P : ∀ (F : Type) [Field F], Prop}
    (hP : IsRingFormula (α := Empty) fun F _ _ ↦ P F) {A K : Type} [Field A] [Field K]
    (hA : A ≅[Language.ring] K) : P A ↔ P K := by
  obtain ⟨φ, hφ⟩ := hP
  exact (hφ A default).symm.trans ((elementarilyEquivalent_iff.mp hA φ).trans (hφ K default))

end IsRingFormula

/-- Substituting a term in a predicate. -/
theorem IsRingPredicate.comp {D : ∀ (F : Type) [Field F], F → Prop} (hD : IsRingPredicate D)
    {t : ∀ (F : Type) [Field F], (α → F) → F} (ht : IsRingTerm t) :
    IsRingFormula fun F _ v ↦ D F (t F v) := by
  obtain ⟨φ, hφ⟩ := hD
  obtain ⟨s, hs⟩ := ht
  refine ⟨BoundedFormula.subst φ fun _ ↦ s, fun F _ v ↦ ?_⟩
  rw [Formula.Realize, BoundedFormula.realize_subst]
  exact (hφ F _).trans (by rw [hs])

/-- Terms of the language of rings commute with ring homomorphisms. -/
theorem realize_term_ringHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (t : Language.ring.Term α) (v : α → R) :
    t.realize (fun a ↦ f (v a)) = f (t.realize v) := by
  induction t with
  | var a => rfl
  | func g ts ih =>
    cases g with
    | add => exact (congrArg₂ (· + ·) (ih 0) (ih 1)).trans (map_add f _ _).symm
    | mul => exact (congrArg₂ (· * ·) (ih 0) (ih 1)).trans (map_mul f _ _).symm
    | neg => exact (congrArg (- ·) (ih 0)).trans (map_neg f _).symm
    | zero => exact (map_zero f).symm
    | one => exact (map_one f).symm

end SectionConjecture.Standard
