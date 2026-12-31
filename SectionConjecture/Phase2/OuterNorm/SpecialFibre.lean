import SectionConjecture.Phase2.OuterNorm.Factors
import SectionConjecture.Phase2.OuterNorm.Integral

/-!
# Isolation in the special fibre of the outer norm equations

For §5, `prop:arbitrary-roots`, of *The p-adic section conjecture*. Write
`J = (X - a)(X - b)` and `1 + X^ℓ = J D`. In the special fibre the two
factors are `J P₁` and `J U₁`, with `U₁ = P₁ + D B`. After fixing the
values of the second factor at d+1 points, the d gluing conditions at
the roots of D and one further evaluation control the first factor.
All coordinates are then integral over the residue field, even when q
is the residue characteristic.
-/

namespace SectionConjecture.Phase2.OuterNorm

open Polynomial

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {q d : ℕ} {a b : L}

/-- Recover the unknown power from values of a product away from the
prescribed linear factor. -/
private theorem factor_mem {Q P : L[X]} {S : Finset L} (hq : 0 < q)
    (ha : IsIntegral k a) (hP : P = (X - C a) ^ (q - 2) * Q ^ q)
    (hdeg : Q.natDegree < S.card) (hn : ∀ x ∈ S, IsIntegral k x)
    (hne : a ∉ S) (he : ∀ x ∈ S, IsIntegral k (P.eval x)) :
    Q ∈ integralPolys k L := by
  apply mem_integralPolys.mpr
  refine isIntegral_coeff_of_eval_pow_at_integral_nodes (v := id) hq.ne' hdeg
    (Set.injOn_id _) hn ?_
  intro x hx
  have hm : (x - a) ^ (q - 2) ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (fun h ↦ hne (h ▸ hx)))
  have hv := (he x hx).mul (((hn x hx).sub ha).pow (q - 2)).inv
  rw [hP, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_pow,
    mul_comm _ (Q.eval x ^ q), mul_assoc, mul_inv_cancel₀ hm, mul_one] at hv
  exact hv

/-- The principal variables of the divided norm equation are integral over
the residue field. At the nodes in T either the value is fixed, or the two
factors agree by gluing. -/
theorem integral_factors [IsAlgClosed L] {P₁ U₁ H₁ D B : L[X]} {S T : Finset L}
    (hq : 0 < q) (ha : IsIntegral k a) (hb : IsIntegral k b)
    (hD : D.Monic) (hd : D ∈ integralPolys k L)
    (hU : U₁ = P₁ + D * B) (hcop : IsCoprime P₁ U₁)
    (hprod : P₁ * U₁ = ((X - C a) * (X - C b)) ^ (q - 2) * H₁ ^ q)
    (hua : U₁.eval a ≠ 0) (hpb : P₁.eval b ≠ 0)
    (hpdeg : P₁.natDegree = q - 2 + q * d) (hudeg : U₁.natDegree = q - 2 + q * d)
    (hS : d < S.card) (hT : d < T.card) (hSb : b ∉ S) (hTa : a ∉ T)
    (hs : ∀ x ∈ S, IsIntegral k x) (ht : ∀ x ∈ T, IsIntegral k x)
    (he : ∀ x ∈ S, IsIntegral k (U₁.eval x))
    (hf : ∀ x ∈ T, IsIntegral k (P₁.eval x) ∨ D.eval x = 0) :
    P₁ ∈ integralPolys k L ∧ U₁ ∈ integralPolys k L ∧
      H₁ ∈ integralPolys k L ∧ B ∈ integralPolys k L := by
  obtain ⟨Q, R, hQ, hR, hH⟩ := extract_outer_norm_factors hq hcop hprod hua hpb
  have hp0 : P₁ ≠ 0 := fun h ↦ hpb (by rw [h, eval_zero])
  have hu0 : U₁ ≠ 0 := fun h ↦ hua (by rw [h, eval_zero])
  have hrd := natDegree_outer_norm_factor hq hu0 hR hudeg
  have hqd := natDegree_outer_norm_factor hq hp0 hQ hpdeg
  have hr := factor_mem hq hb hR (hrd.trans_lt hS) hs hSb he
  have hu : U₁ ∈ integralPolys k L := by
    rw [hR]
    exact mul_mem (pow_mem (linear_mem hb) _) (pow_mem hr _)
  have hq' : Q ∈ integralPolys k L := by
    refine factor_mem hq ha hQ (hqd.trans_lt hT) ht hTa fun x hx ↦ ?_
    rcases hf x hx with h | h
    · exact h
    · have hv := eval_integral hu (ht x hx)
      rwa [hU, eval_add, eval_mul, h, zero_mul, add_zero] at hv
  have hp : P₁ ∈ integralPolys k L := by
    rw [hQ]
    exact mul_mem (pow_mem (linear_mem ha) _) (pow_mem hq' _)
  refine ⟨hp, hu, hH.symm ▸ mul_mem hq' hr, of_monic_mul_mem hD hd ?_⟩
  rw [show D * B = U₁ - P₁ by rw [hU, add_sub_cancel_left]]
  exact sub_mem hu hp

/-- The two divided equations at each exceptional node determine the
values of the affine corrections up to taking q-th roots. The sum of the
two quotients is nonzero because exactly one quotient vanishes. The
coefficient q in the second equation is allowed to vanish. -/
theorem integral_corrections {P₁ U₁ H₁ B c e : L[X]}
    (hq : 0 < q) (ha : IsIntegral k a) (hb : IsIntegral k b) (hab : a ≠ b)
    (hp : P₁ ∈ integralPolys k L) (hu : U₁ ∈ integralPolys k L)
    (hh : H₁ ∈ integralPolys k L) (hB : B ∈ integralPolys k L)
    (hc : c.natDegree ≤ 1) (he : e.natDegree ≤ 1)
    (hs : ∀ x, x = a ∨ x = b → (P₁ + U₁).eval x ≠ 0)
    (hv : ∀ x, x = a ∨ x = b → c.eval x ^ q = -(B.eval x ^ 2))
    (hw : ∀ x, x = a ∨ x = b →
      e.eval x * (P₁ + U₁).eval x = q * c.eval x ^ (q - 1) * H₁.eval x) :
    c ∈ integralPolys k L ∧ e ∈ integralPolys k L := by
  classical
  let S : Finset L := {a, b}
  have hn (x : L) : x ∈ S ↔ x = a ∨ x = b := by simp [S]
  have hi (x : L) (hx : x ∈ S) : IsIntegral k x := by
    rcases (hn x).mp hx with rfl | rfl
    · exact ha
    · exact hb
  have hcard : 1 < S.card := by simp [S, hab]
  have hc' : c ∈ integralPolys k L := by
    refine mem_integralPolys.mpr (isIntegral_coeff_of_eval_pow_at_integral_nodes
      (v := id) hq.ne' (hc.trans_lt hcard) (Set.injOn_id _) hi ?_)
    intro x hx
    rw [id_eq, hv x ((hn x).mp hx)]
    exact ((eval_integral hB (hi x hx)).pow 2).neg
  refine ⟨hc', mem_integralPolys.mpr (isIntegral_coeff_of_eval_pow_at_integral_nodes
    (v := id) one_ne_zero (he.trans_lt hcard) (Set.injOn_id _) hi ?_)⟩
  intro x hx
  have hx' := (hn x).mp hx
  have hxk := hi x hx
  rw [id_eq, pow_one, ← mul_inv_cancel_right₀ (hs x hx') (e.eval x), hw x hx']
  exact (((isIntegral_natCast q).mul ((eval_integral hc' hxk).pow _)).mul
    (eval_integral hh hxk)).mul (eval_integral (add_mem hp hu) hxk).inv

end SectionConjecture.Phase2.OuterNorm
