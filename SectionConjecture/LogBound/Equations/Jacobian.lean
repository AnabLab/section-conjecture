import OAI.NumberTheory.PowerFree.Jacobians
import SectionConjecture.AbelianVarieties.Transcendence

/-!
# Equations with a nonsingular minor for the projected tuple

For Lemma 12.2 (`lem:equations`). Choose the free coordinates from the
tuple itself, and apply OpenAI/math's diagonal Jacobian construction.
The number of free coordinates is bounded by trdeg over the ground
field. The equations and the open condition are simultaneous.
-/

open MvPolynomial
open OAI.QuarticPowerFree

namespace SectionConjecture.LogBound.Equations

noncomputable section

variable {k L : Type} [Field k] [Field L] [Algebra k L] {ι : Type}

namespace Relations

/-- Equations in the ambient coordinates. Each dependent coordinate
has one equation involving only itself and the free coordinates. -/
structure System (k : Type) [Field k] (ι : Type) (h : ℕ) where
  free : Set ι
  bound : Nat.card free < h
  poly : ↥(freeᶜ) → MvPolynomial ι k
  vars : ∀ i, ((poly i).vars : Set ι) ⊆ insert i.val free

namespace System

variable {h : ℕ} (E : System k ι h)

/-- The fixed principal open given by a nonzero diagonal minor,
expressed one diagonal entry at a time. -/
structure At {R : Type} [CommRing R] [Algebra k R] (w : ι → R) : Prop where
  vanish : ∀ i, aeval w (E.poly i) = 0
  pivot : ∀ i, aeval w (pderiv i.val (E.poly i)) ≠ 0

theorem offdiag (i j : ↥(E.freeᶜ)) (hij : j ≠ i) : pderiv j.val (E.poly i) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hj
  rcases E.vars i hj with h | h
  · exact hij (Subtype.ext h)
  · exact j.property h

end System

variable [Finite ι]

/-- Maximal algebraic independence among the given entries gives
one nontrivial relation for each omitted coordinate. -/
theorem maximal (k : Type) [Field k] [Algebra k L] (w : ι → L) :
    ∃ J : Set ι, AlgebraicIndependent k (fun i : J => w i.val) ∧
      ∀ i : ↥(Jᶜ), ∃ p : MvPolynomial ι k, p ≠ 0 ∧
        (p.vars : Set ι) ⊆ insert i.val J ∧ aeval w p = 0 := by
  classical
  let S : Set (Set ι) := {J | AlgebraicIndependent k (fun i : J => w i.val)}
  obtain ⟨J, hJ, hm⟩ := S.toFinite.exists_maximal
    (show S.Nonempty from ⟨∅, algebraicIndependent_empty_type⟩)
  refine ⟨J, hJ, ?_⟩
  intro i
  let I := insert i.val J
  have h : ¬AlgebraicIndependent k (fun j : I => w j.val) := by
    intro hi
    have hj : I ⊆ J := hm (show I ∈ S from hi) (Set.subset_insert ..)
    exact i.property (hj (Set.mem_insert ..))
  rw [algebraicIndependent_iff] at h
  push Not at h
  obtain ⟨p, hp, hp'⟩ := h
  let f : I → ι := Subtype.val
  refine ⟨rename f p, (map_ne_zero_iff _ (rename_injective f Subtype.val_injective)).mpr hp',
    ?_, ?_⟩
  · intro j hj
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (vars_rename f p hj)
    exact t.property
  · rw [aeval_rename]
    exact hp

theorem bound (w : ι → L) {D : IntermediateField k L} {h : ℕ}
    (hw : ∀ i, w i ∈ D) (hd : Algebra.trdeg k D < (h : Cardinal)) {J : Set ι}
    (hj : AlgebraicIndependent k (fun i : J => w i.val)) : Nat.card J < h := by
  let v : J → D := fun j => ⟨w j.val, hw _⟩
  have hi : AlgebraicIndependent k v := by
    apply algebraicIndependent_iff.mpr
    intro P hP
    apply algebraicIndependent_iff.mp hj
    have he := congrArg D.val hP
    rw [comp_aeval_apply, map_zero] at he
    exact he
  have le := hi.cardinalMk_le_trdeg.trans_lt hd
  let := Fintype.ofFinite J
  rw [Cardinal.mk_fintype] at le
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast le

/-- The separability step in Lemma 12.2. Apply the pinned
`OAI.QuarticPowerFree.exists_relation_with_nonzero_pderiv` to
one relation for each dependent coordinate. -/
theorem exists_system [CharZero k] (w : ι → L) {D : IntermediateField k L} {h : ℕ}
    (hw : ∀ i, w i ∈ D) (hd : Algebra.trdeg k D < (h : Cardinal)) :
    ∃ E : System k ι h, E.At w := by
  classical
  obtain ⟨J, hj, he⟩ := maximal k w
  have H (i : ↥(Jᶜ)) : ∃ q : MvPolynomial ι k, (q.vars : Set ι) ⊆ insert i.val J ∧
      aeval w q = 0 ∧ aeval w (pderiv i.val q) ≠ 0 := by
    obtain ⟨p, hp, hv, hz⟩ := he i
    obtain ⟨q, _, hv', _, hz', hq⟩ :=
      exists_relation_with_nonzero_pderiv w J hj i.val p hp hv hz
    exact ⟨q, hv', hz', hq⟩
  choose q hv hz hp using H
  exact ⟨⟨J, bound w hw hd hj, q, hv⟩, hz, hp⟩

end Relations

end
end SectionConjecture.LogBound.Equations
