import SectionConjecture.Phase2.OuterNorm.Construction
import SectionConjecture.Phase2.OuterNorm.IntegralCoordinates

/-!
# An isolated solution of the divided norm system

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*.
Choose the parameters of the sampling constraints after constructing
the two factors. The chosen solution lies in the open set where all
geometric solutions have integral coordinates. Record also the properties
of this particular solution needed after lifting.
-/

namespace SectionConjecture.Phase2.OuterNorm.Parameters

open Polynomial

variable {k : Type*} [Field k] {a b : k} {d q n : ℕ}

omit [Field k] in
private theorem exists_sample [Infinite k] (S : Finset k) (ha : a ∉ S) (hb : b ∉ S)
    (hcard : S.card = d) :
    ∃ (t : k) (v : Fin (d + 1) → k), Function.Injective v ∧
      (∀ i, v i ≠ a) ∧ (∀ i, v i ≠ b) ∧ ∀ i, v i = t ∨ v i ∈ S := by
  classical
  obtain ⟨t, ht⟩ := (insert a (insert b S)).exists_notMem
  simp only [Finset.mem_insert, not_or] at ht
  let T := insert t S
  have hc : Fintype.card T = d + 1 := by
    rw [Fintype.card_coe, Finset.card_insert_of_notMem ht.2.2, hcard]
  let e : Fin (d + 1) ≃ T := (Fintype.equivFinOfCardEq hc).symm
  let v (i : Fin (d + 1)) := (e i).val
  have hv (i) : v i = t ∨ v i ∈ S := Finset.mem_insert.mp (e i).property
  refine ⟨t, v, Subtype.val_injective.comp e.injective, fun i h ↦ ?_, fun i h ↦ ?_, hv⟩
  · rcases hv i with h' | h'
    · exact ht.1 (h'.symm.trans h)
    · exact ha (h ▸ h')
  · rcases hv i with h' | h'
    · exact ht.2.1 (h'.symm.trans h)
    · exact hb (h ▸ h')

/-- A point of the open set with the prescribed special-fibre properties
of the original first factor, the quotient B and the proposed root. -/
structure Initial (s : Parameters k d) (q n : ℕ) (f : Unknowns k) : Prop where
  sample : s.Sampling
  bounded : f.Bounded n d
  solution : ∀ j, s.values q n f j = 0
  good : openValue f.P₁ (f.P₁ + s.D * f.B) n s.a s.b ≠ 0
  degP : f.P₁.natDegree = n
  degH : f.H₁.natDegree = 2 * d
  vanish : f.P₁.eval s.a = 0
  unit : f.B.eval s.a ≠ 0
  coprime : IsCoprime (s.J * f.P₁) f.B

/-- For any list of distinct ordinary nodes disjoint from the two
exceptional nodes, there is a choice of sample points and values giving
an isolated special solution. The isolation test is `Sampling.integral`. -/
theorem exists_initial [IsAlgClosed k] (hab : a ≠ b) (hq : 2 < q) (hn : n = q - 2 + q * d)
    (S : Finset k) (ha : a ∉ S) (hb : b ∉ S) (hcard : S.card = d)
    {D : k[X]} (hD : D = ∏ x ∈ S, (X - C x)) :
    ∃ (v w : Fin (d + 1) → k) (t r : k) (f : Unknowns k),
      (Parameters.mk 0 a b D v w t r).Initial q n f := by
  have hm : D.Monic := hD.symm ▸ monic_prod_X_sub_C id S
  have hd : D.natDegree = d := by
    rw [hD]
    exact (Lagrange.natDegree_nodal (s := S) (v := id)).trans hcard
  obtain ⟨P, U, H, B, c, e, h, hc, he, hce⟩ := exists_special_solution hab hq S ha hb hcard
  rw [← hD] at h
  obtain ⟨t, v, hv, hva, hvb, hvS⟩ := exists_sample S ha hb hcard
  let f : Unknowns k := ⟨P, B, H, e, c⟩
  let w i := U.eval (v i)
  let s := Parameters.mk 0 a b D v w t (P.eval t)
  have hs : s.Sampling := by
    refine ⟨rfl, hab, hm, hd, hv, hva, hvb, fun i ↦ ?_⟩
    rcases hvS i with hi | hi
    · exact .inl hi
    · right
      change D.eval (v i) = 0
      rw [hD]
      exact Lagrange.eval_nodal_at_node (v := id) hi
  have hP : P.natDegree = n := h.degP.trans hn.symm
  have hU : U.natDegree = n := h.degU.trans hn.symm
  have hf : f.Bounded n d :=
    ⟨hP.le, by rw [hn]; exact h.degB, h.degH.le, he, hc⟩
  have hz : f.Vanishes q n 0 a b D := by
    apply (f.vanishes_zero_iff hf hq hn hab hd).mpr
    simp only [f, ← h.glue]
    exact ⟨h.norm, fun x hx ↦ (hce x hx).1, fun x hx ↦ (hce x hx).2⟩
  have hpa : P.eval a = 0 := by
    apply (mul_eq_zero_iff_right h.left).mp
    rw [← eval_mul, h.norm]
    simp [zero_pow (Nat.sub_pos_of_lt hq).ne']
  refine ⟨v, w, t, P.eval t, f, hs, hf, (s.values_zero_iff q n f).mpr
    ⟨hz, fun i ↦ ?_, rfl⟩, ?_, hP, h.degH, hpa, h.unit a (.inl rfl), h.coprime_full⟩
  · exact congrArg (eval (v i)) h.glue.symm
  · change openValue P (P + D * B) n a b ≠ 0
    rw [← h.glue]
    exact (openValue_ne_zero_iff hP.le hU.le).mpr ⟨hP, hU, h.left, h.right, h.coprime⟩

end SectionConjecture.Phase2.OuterNorm.Parameters
