import SectionConjecture.LogBound.Kummer.Length

/-!
# The saturation cost in Proposition 11.1 (`prop:kummer2`)

The simultaneous approximation lemma gives the consequence of (11.3)
needed for descent. With r generators of length at most 2^h in the
normalized seminorm, the order of each saturation class is at most
2^((h+r)r). No generation assumption on the saturation is used.
-/

namespace SectionConjecture.LogBound.Kummer

noncomputable section

variable {Γ M : Type} [Group Γ] [AddCommGroup M]
  {ρ : Γ →* AddMonoid.End M} {P X : M} {a q r : ℕ}

private theorem residual_eq {D : ℕ} {u : Fin r → M} {v w : Fin r → ℤ}
    (hX : a • X = ∑ i, w i • u i) :
    a • (D • X - ∑ i, v i • u i) =
      ∑ i, ((D : ℤ) * w i - a * v i) • u i := by
  rw [smul_sub, smul_comm a D, hX, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_smul, mul_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

namespace Length

theorem packing (H : Length ρ) {u : Fin r → M} (hu : ∀ i g, ρ g (u i) = u i)
    {T : ℝ} (hT : 0 ≤ T) (hb : ∀ i, H.val (u i) ≤ T)
    (ha : 0 < a) (hq : r * T < (q : ℝ)) (hx : ∀ g, ρ g X = X)
    {w : Fin r → ℤ} (hX : a • X = ∑ i, w i • u i) :
    ∃ D : ℕ, 0 < D ∧ D ≤ q ^ r ∧ ∃ v : Fin r → ℤ, ∃ k : ℕ, 0 < k ∧
      k • (D • X) = k • ∑ i, v i • u i := by
  have hq' : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
  obtain ⟨D, hD, hDq, v, hv⟩ := simultaneous ha (by exact_mod_cast hq' : 0 < q) w
  let Y := D • X - ∑ i, v i • u i
  have hy : ∀ g, ρ g Y = Y := by
    intro g
    unfold Y
    rw [map_sub, map_nsmul, hx, map_sum]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [map_zsmul, hu])
  have hsmall : H.val (a • Y) < a := by
    unfold Y
    rw [residual_eq hX]
    exact H.residual hu hT hb ha hq hv
  obtain ⟨k, hk, he⟩ := H.torsion hy ha hsmall
  exact ⟨D, hD, hDq, v, k, hk, sub_eq_zero.mp ((smul_sub k _ _).symm.trans he)⟩

end Length

namespace Order

/-- Height control of a fixed list of generators for the integral order.
The number of generators can exceed its rank. -/
def HeightBound (E : Order ρ) (P : M) (r h : ℕ) : Prop :=
  ∃ (H : Length ρ) (u : Fin r → M →+ M),
    (∀ i, u i ∈ E.lattice) ∧
    (∀ φ ∈ E.lattice, ∃ w : Fin r → ℤ, φ = ∑ i, w i • u i) ∧
    ∀ i, H.val (u i P) ≤ (2 : ℝ) ^ h

theorem HeightBound.index {E : Order ρ} {h : ℕ} (hb : E.HeightBound P r h)
    (hp : ∀ g, ρ g P = P) : E.IndexBound P ((r + h) * r) := by
  obtain ⟨H, u, hu, hspan, hsize⟩ := hb
  intro X hx a ha φ hφ hX
  obtain ⟨w, rfl⟩ := hspan φ hφ
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply] at hX
  have he (i : Fin r) (g : Γ) : ρ g (u i P) = u i P := by rw [E.defined _ (hu i), hp]
  have hq : (r : ℝ) * 2 ^ h < ((2 ^ (r + h) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast (Nat.lt_two_pow_self (n := r))) (by positivity)
  obtain ⟨D, hD, hDq, v, k, hk, heq⟩ := H.packing he (by positivity) hsize ha hq hx hX
  rw [← pow_mul] at hDq
  refine ⟨D, hD, hDq, ∑ i, v i • u i, E.lattice.sum_mem (fun i _ =>
    E.lattice.zsmul_mem (hu i) _), k, hk, ?_⟩
  simpa only [AddMonoidHom.finsetSum_apply, AddMonoidHom.zsmul_apply] using heq

end Order
end
end SectionConjecture.LogBound.Kummer
