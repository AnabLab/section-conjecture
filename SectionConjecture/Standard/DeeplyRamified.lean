import Mathlib.GroupTheory.CosetCover
import SectionConjecture.Standard.HenselianPowerRoots
import SectionConjecture.Standard.PadicFiniteExtension

/-!
# Units of a valued field without levels, and symbols
-/

open IsLocalRing
open scoped Pointwise

namespace SectionConjecture.Standard

/-- Let `Q` be a local ring of characteristic `p` with finitely many classes of units modulo `p`-th
powers, in which every nonunit is a unit times the `p`-th power of a nonunit. Then every element
of `Q` is a `p`-th power.

By B. H. Neumann's lemma the subring `Q ^ p` has finite index in `Q`, since `Q` is covered by
finitely many translates of the `u Q ^ p`. So it contains an ideal `I` of finite index. A nonunit
is a unit times `y ^ (p ^ k)` with `y` a nonunit, for every `k`, so it lies in `I`; and the finite
field `Q / I`, if it is not zero, is perfect. -/
theorem frobenius_surjective_of_finiteIndex {p : ℕ} [Fact p.Prime] {Q : Type*} [CommRing Q]
    [IsLocalRing Q] [CharP Q p] [(powMonoidHom p : Qˣ →* Qˣ).range.FiniteIndex]
    (h : ∀ x : Q, ¬ IsUnit x → ∃ (u : Qˣ) (y : Q), ¬ IsUnit y ∧ x = u * y ^ p) :
    Function.Surjective (frobenius Q p) := by
  have hp : p.Prime := Fact.out
  let H : AddSubgroup Q := (frobenius Q p).range.toAddSubgroup
  have hH (x : Q) : x ∈ H ↔ ∃ y, y ^ p = x := Iff.rfl
  let P := (powMonoidHom p : Qˣ →* Qˣ).range
  let uH (u : Qˣ) : AddSubgroup Q := H.map (AddMonoidHom.mulLeft (u : Q))
  -- `Q` is covered by finitely many cosets
  have hfin : H.FiniteIndex := by
    have : Fintype (Qˣ ⧸ P) := Fintype.ofFinite _
    have hcov : ⋃ i ∈ (Finset.univ : Finset ((Qˣ ⧸ P) × Bool)),
        (if i.2 then (0 : Q) else -1) +ᵥ (uH i.1.out : Set Q) = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      have key (v : Qˣ) : (v : Q) ∈ uH (v : Qˣ ⧸ P).out := by
        obtain ⟨⟨_, w, rfl⟩, hw⟩ := QuotientGroup.mk_out_eq_mul P v
        refine ⟨((w⁻¹ : Qˣ) : Q) ^ p, (hH _).2 ⟨_, rfl⟩, ?_⟩
        rw [hw]
        change ((v * w ^ p : Qˣ) : Q) * ((w⁻¹ : Qˣ) : Q) ^ p = v
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel_right]
      by_cases hx : IsUnit x
      · obtain ⟨v, rfl⟩ := hx
        refine Set.mem_iUnion₂.2 ⟨((v : Qˣ ⧸ P), true), Finset.mem_univ _, ?_⟩
        simpa using key v
      · obtain ⟨v, hv⟩ : IsUnit (1 + x) := by
          rcases isUnit_or_isUnit_of_add_one (a := 1 + x) (b := -x) (by ring) with h | h
          · exact h
          · exact absurd ((IsUnit.neg_iff x).1 h) hx
        refine Set.mem_iUnion₂.2 ⟨((v : Qˣ ⧸ P), false), Finset.mem_univ _, ?_⟩
        refine ⟨1 + x, hv ▸ key v, ?_⟩
        simp
    obtain ⟨⟨u, b⟩, -, hu⟩ := AddSubgroup.exists_finiteIndex_of_leftCoset_cover hcov
    have hcomap : (uH u.out).comap (AddMonoidHom.mulLeft (u.out : Q)) = H :=
      AddSubgroup.comap_map_eq_self_of_injective (u.out.isUnit.mul_right_injective) H
    rw [← hcomap]
    infer_instance
  -- the largest ideal in `Q ^ p`
  let I : Ideal Q :=
    { carrier := {x | ∀ q, x * q ∈ H}
      add_mem' := fun hx hy q ↦ by rw [add_mul]; exact H.add_mem (hx q) (hy q)
      zero_mem' := fun q ↦ by rw [zero_mul]; exact H.zero_mem
      smul_mem' := fun c x hx q ↦ by
        rw [smul_eq_mul, mul_comm c, mul_assoc]; exact hx _ }
  have hI (x : Q) : x ∈ I ↔ ∀ q, x * q ∈ H := Iff.rfl
  have hIH {x : Q} (hx : x ∈ I) : x ∈ H := by simpa using hx 1
  have hHH {x y : Q} (hx : x ∈ H) (hy : y ∈ H) : x * y ∈ H := by
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩
  have : Finite (Q ⧸ I) := by
    have : Finite (Q ⧸ H) := inferInstance
    -- `x` acts on `Q / Q ^ p` if `x ∈ Q ^ p`
    let J : AddSubgroup Q := H ⊓ ⨅ q : Q ⧸ H, H.comap (AddMonoidHom.mulRight q.out)
    have h1 : (⨅ q : Q ⧸ H, H.comap (AddMonoidHom.mulRight q.out)).FiniteIndex :=
      AddSubgroup.finiteIndex_iInf fun q ↦ inferInstance
    have hJ : J.FiniteIndex := inferInstance
    have hJI : J ≤ Submodule.toAddSubgroup I := by
      rintro x ⟨hx, hx'⟩ q
      obtain ⟨⟨r, hr⟩, hr'⟩ := QuotientAddGroup.mk_out_eq_add H q
      have h1 : x * (q : Q ⧸ H).out ∈ H := (AddSubgroup.mem_iInf.1 hx') q
      rw [hr', mul_add] at h1
      exact (H.add_mem_cancel_right (hHH hx hr)).1 h1
    have : (Submodule.toAddSubgroup I).FiniteIndex := AddSubgroup.finiteIndex_of_le hJI
    exact (inferInstance : Finite (Q ⧸ Submodule.toAddSubgroup I))
  -- nonunits lie in `I`
  have hnon (x : Q) (hx : ¬ IsUnit x) : x ∈ I := by
    have hpow (k : ℕ) : ∀ x : Q, ¬ IsUnit x → ∃ (u : Qˣ) (y : Q), ¬ IsUnit y ∧
        x = u * y ^ (p ^ k) := by
      induction k with
      | zero => exact fun x hx ↦ ⟨1, x, hx, by simp⟩
      | succ k ih =>
        intro x hx
        obtain ⟨u, y, hy, rfl⟩ := ih x hx
        obtain ⟨v, z, hz, rfl⟩ := h y hy
        exact ⟨u * v ^ (p ^ k), z, hz, by push_cast; ring⟩
    obtain ⟨u, y, hy, rfl⟩ := hpow (Nat.card (Q ⧸ I)) x hx
    refine I.mul_mem_left _ ?_
    obtain ⟨i, j, hij, hy'⟩ : ∃ i j : Fin (Nat.card (Q ⧸ I) + 1), i < j ∧
        (Ideal.Quotient.mk I y) ^ (i : ℕ) = Ideal.Quotient.mk I y ^ (j : ℕ) := by
      have : Fintype (Q ⧸ I) := Fintype.ofFinite _
      obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (Nat.card (Q ⧸ I) + 1) ↦ Ideal.Quotient.mk I y ^ (i : ℕ))
        (by rw [Fintype.card_fin, Nat.card_eq_fintype_card]; omega)
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨i, j, h, he⟩
      · exact ⟨j, i, h, he.symm⟩
    have h1 : y ^ (i : ℕ) * (1 - y ^ ((j : ℕ) - i)) ∈ I := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' (Fin.lt_def.1 hij).le,
        ← Ideal.Quotient.eq, map_pow, map_pow]
      exact hy'
    have hu : IsUnit (1 - y ^ ((j : ℕ) - i)) := by
      rcases isUnit_or_isUnit_of_add_one (a := 1 - y ^ ((j : ℕ) - i)) (b := y ^ ((j : ℕ) - i))
        (by ring) with h | h
      · exact h
      · exact absurd ((isUnit_pow_iff (Nat.sub_ne_zero_of_lt (Fin.lt_def.1 hij))).1 h) hy
    have h2 : y ^ (i : ℕ) ∈ I := (Ideal.mul_unit_mem_iff_mem I hu).1 h1
    refine I.pow_mem_of_pow_mem h2 ((Nat.lt_succ_iff.1 i.2).trans ?_)
    exact (Nat.lt_pow_self hp.one_lt).le
  intro x
  by_cases hI1 : (1 : Q) ∈ I
  · obtain ⟨y, hy⟩ := hIH (I.mul_mem_left x hI1)
    exact ⟨y, by simpa using hy⟩
  · have hmax : I = maximalIdeal Q := by
      refine le_antisymm (le_maximalIdeal fun h ↦ hI1 (h ▸ Submodule.mem_top)) fun x hx ↦ hnon x hx
    have : I.IsMaximal := hmax ▸ maximalIdeal.isMaximal Q
    let : Field (Q ⧸ I) := Ideal.Quotient.field I
    have : CharP (Q ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
      rw [← map_natCast (Ideal.Quotient.mk I), CharP.cast_eq_zero, map_zero])
    obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.1
      (frobenius_inj (Q ⧸ I) p)) (Ideal.Quotient.mk I x)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : x - y ^ p ∈ H := hIH (by rw [← Ideal.Quotient.eq, map_pow]; exact hy.symm)
    have h2 := H.add_mem h1 ((hH _).2 ⟨y, rfl⟩)
    rw [sub_add_cancel] at h2
    exact h2

end SectionConjecture.Standard
