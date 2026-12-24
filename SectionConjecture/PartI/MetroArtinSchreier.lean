import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The residue polynomial of the Artin–Schreier valuations is irreducible (§3, D3.7)

In the Gauss point of a disk at the level `j` (draft §3, `metrodisks.tex` l.145–180), the residue
field is `κ(S)` with `S` transcendental over `κ = 𝔽̄_p`, and the reduction of the Kummer equation is
`e (V^p − V)^{p^{j−1}} = P(S)` with `1 ≤ deg P < p` (eq:asredmetro). This file states that this
polynomial in `V` is irreducible over `κ(S)`, which gives the residue degree `p^j` used by
`exists_artinSchreier_extensions` and `adjoin_eq_top_of_topLevel` (`MetroResidueDisk.lean`).

The proof is a weighted-degree (Newton polygon) argument over `k[t]`: giving `X` the weight `D`
and `t` the weight `N`, the polynomial has weighted degree `D N`, reached only at `X^N` and `t^D`.
-/

open Polynomial

namespace SectionConjecture

namespace MetroArtinSchreier

variable {k : Type*} [Field k]

/-- The substitution `G(X, t) ↦ G(Y T^D, T^N)` from `k[t][X]` to `k[Y][T]`: the `T`-degree of the
image is the weighted degree of `G` for the weights `D` on `X` and `N` on `t`. -/
noncomputable def weightSubst (N D : ℕ) : k[X][X] →+* k[X][X] :=
  eval₂RingHom ((mapRingHom C).comp (expand k N).toRingHom) (C X * X ^ D)

/-- `weightSubst` sends a constant `g(t)` to `g(T^N)`. -/
theorem weightSubst_C (N D : ℕ) (g : k[X]) :
    weightSubst N D (C g) = (expand k N g).map C := by
  simp [weightSubst]

/-- `weightSubst` sends `X` to `Y T^D`. -/
theorem weightSubst_X (N D : ℕ) : weightSubst (k := k) N D X = C X * X ^ D := by
  simp [weightSubst]

/-- Setting `Y = 0` in the substitution leaves `g₀(T^N)`, `g₀` the constant coefficient. -/
theorem map_eval_zero_weightSubst (N D : ℕ) (G : k[X][X]) :
    (weightSubst N D G).map (evalRingHom 0) = expand k N (G.coeff 0) := by
  have h : (mapRingHom (evalRingHom (0 : k))).comp (weightSubst N D) =
      (expand k N).toRingHom.comp constantCoeff := by
    refine ringHom_ext (fun a => ?_) ?_
    · have h0 : (evalRingHom (0 : k)).comp C = RingHom.id k := RingHom.ext fun _ => eval_C
      simp [weightSubst_C, Polynomial.map_map, h0]
    · simp [weightSubst_X]
  simpa [constantCoeff_apply] using RingHom.congr_fun h G

/-- The coefficient of `Y^r T^{D r}` in the substitution of `G`, of degree `r` with constant
leading coefficient `a`, is `a`. -/
theorem coeff_coeff_weightSubst (N D : ℕ) (G : k[X][X]) (a : k)
    (hG : G.leadingCoeff = C a) :
    ((weightSubst N D G).coeff (D * G.natDegree)).coeff G.natDegree = a := by
  rw [weightSubst, coe_eval₂RingHom, eval₂_eq_sum_range, finsetSum_coeff, finsetSum_coeff,
    Finset.sum_eq_single G.natDegree]
  · simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, mul_pow, ← C_pow, ← pow_mul, ← mul_assoc]
    rw [← leadingCoeff, hG, expand_C, map_C, ← C_mul, coeff_mul_X_pow']
    simp only [mul_comm, Nat.sub_self, le_refl, ite_true, coeff_C_zero]
    rw [coeff_mul_C, coeff_X_pow_self, one_mul]
  · intro i _ hi
    simp only [RingHom.coe_comp, Function.comp_apply, coe_mapRingHom, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, mul_pow, ← C_pow, ← pow_mul, ← mul_assoc, coeff_mul_X_pow', coeff_mul_C,
      coeff_map]
    split_ifs
    · rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h => absurd h.symm hi]
    · rfl
  · simp

variable (p : ℕ) [hp : Fact p.Prime] (e : k) (P : k[X]) (m : ℕ)

/-- Over `k[t]`, `e (X^p − X)^{p^m} − P(t)` has degree `p^{m+1}` and leading coefficient `e`. -/
theorem natDegree_leadingCoeff_twist (he : e ≠ 0) :
    (C (C e) * (X ^ p - X) ^ (p ^ m) - C P : k[X][X]).natDegree = p ^ (m + 1) ∧
      (C (C e) * (X ^ p - X) ^ (p ^ m) - C P : k[X][X]).leadingCoeff = C e := by
  have hp1 : 1 < p := hp.out.one_lt
  have hdeg1 : (X ^ p - X : k[X][X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp1]
  have hmon : ((X ^ p - X : k[X][X]) ^ (p ^ m)).Monic :=
    (monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp1)).pow _
  have hdegM : ((X ^ p - X : k[X][X]) ^ (p ^ m)).natDegree = p ^ (m + 1) := by
    rw [natDegree_pow, hdeg1, pow_succ]
  have hdegA : (C (C e) * (X ^ p - X) ^ (p ^ m) : k[X][X]).natDegree = p ^ (m + 1) := by
    rw [natDegree_C_mul (by simp [he]), hdegM]
  have hlt : (C P : k[X][X]).natDegree < (C (C e) * (X ^ p - X) ^ (p ^ m) : k[X][X]).natDegree := by
    rw [natDegree_C, hdegA]; positivity
  refine ⟨by rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hdegA], ?_⟩
  rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), leadingCoeff_mul, hmon.leadingCoeff,
    leadingCoeff_C, mul_one]

/-- The constant coefficient of `e (X^p − X)^{p^m} − P(t)` is `−P(t)`. -/
theorem coeff_zero_twist :
    (C (C e) * (X ^ p - X) ^ (p ^ m) - C P : k[X][X]).coeff 0 = -P := by
  simp [coeff_zero_eq_eval_zero, hp.out.ne_zero]

/-- `e (X^p − X)^{p^m} − P(t)` is irreducible over `k[t]` when `1 ≤ deg P < p`; the weighted
degree argument of `irreducible_artinSchreier_twist`. -/
theorem irreducible_twist (he : e ≠ 0) (hd1 : 1 ≤ P.natDegree) (hdp : P.natDegree < p) :
    Irreducible (C (C e) * (X ^ p - X) ^ (p ^ m) - C P : k[X][X]) := by
  obtain ⟨hnatF, hlcF⟩ := natDegree_leadingCoeff_twist p e P m he
  have hF0 := coeff_zero_twist p e P m
  have hP0 : P ≠ 0 := by rintro rfl; simp at hd1
  set N := p ^ (m + 1) with hNdef
  set D := P.natDegree with hDdef
  set F : k[X][X] := C (C e) * (X ^ p - X) ^ (p ^ m) - C P with hFdef
  have hNpos : 0 < N := pow_pos hp.out.pos _
  have hFne : F ≠ 0 := fun h => by rw [h, natDegree_zero] at hnatF; omega
  refine ⟨fun hu => ?_, fun G H hGH => ?_⟩
  · have := natDegree_eq_zero_of_isUnit hu
    omega
  by_contra hcon
  push Not at hcon
  obtain ⟨hGu, hHu⟩ := hcon
  have hG0 : G ≠ 0 := by rintro rfl; simp [hGH] at hFne
  have hH0 : H ≠ 0 := by rintro rfl; simp [hGH] at hFne
  have hlc : G.leadingCoeff * H.leadingCoeff = C e := by rw [← leadingCoeff_mul, ← hGH, hlcF]
  have hunit : IsUnit (G.leadingCoeff * H.leadingCoeff) := by
    rw [hlc]; exact isUnit_C.mpr he.isUnit
  obtain ⟨a, ha, hGa⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_left hunit)
  obtain ⟨b, hb, hHb⟩ := Polynomial.isUnit_iff.mp (isUnit_of_mul_isUnit_right hunit)
  have hpos : ∀ Q : k[X][X], ¬ IsUnit Q → IsUnit Q.leadingCoeff → 1 ≤ Q.natDegree := by
    intro Q hQ hQl
    by_contra h0
    apply hQ
    rw [eq_C_of_natDegree_eq_zero (by omega : Q.natDegree = 0)]
    exact isUnit_C.mpr (by simpa [leadingCoeff, (by omega : Q.natDegree = 0)] using hQl)
  have hr := hpos G hGu (isUnit_of_mul_isUnit_left hunit)
  have hs := hpos H hHu (isUnit_of_mul_isUnit_right hunit)
  have hrs : G.natDegree + H.natDegree = N := by rw [← natDegree_mul hG0 hH0, ← hGH, hnatF]
  -- the weighted degrees
  have hq : (C X * X ^ D : k[X][X]).natDegree ≤ D := natDegree_C_mul_X_pow_le _ _
  have hq1 : ((C X * X ^ D) ^ p - C X * X ^ D : k[X][X]).natDegree ≤ p * D :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hq))
      (hq.trans (Nat.le_mul_of_pos_left _ hp.out.pos)))
  have hΨF : (weightSubst N D F).natDegree ≤ D * N := by
    simp only [hFdef, map_sub, map_mul, map_pow, weightSubst_C, weightSubst_X, expand_C, map_C]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans ?_)
      calc p ^ m * _ ≤ p ^ m * (p * D) := Nat.mul_le_mul_left _ hq1
        _ = D * N := by rw [hNdef, pow_succ]; ring
    · exact natDegree_map_le.trans (by rw [natDegree_expand])
  have hlow : ∀ Q : k[X][X], N * (Q.coeff 0).natDegree ≤ (weightSubst N D Q).natDegree := by
    intro Q
    calc N * (Q.coeff 0).natDegree = (expand k N (Q.coeff 0)).natDegree := by
          rw [natDegree_expand, mul_comm]
      _ = ((weightSubst N D Q).map (evalRingHom 0)).natDegree := by
          rw [map_eval_zero_weightSubst]
      _ ≤ _ := natDegree_map_le
  have htop : ∀ (Q : k[X][X]) (c : k), IsUnit c → Q.leadingCoeff = C c →
      (weightSubst N D Q).coeff (D * Q.natDegree) ≠ 0 := by
    intro Q c hc hQc h
    apply hc.ne_zero
    rw [← coeff_coeff_weightSubst N D Q c hQc, h, coeff_zero]
  have hGt := htop G a ha hGa.symm
  have hHt := htop H b hb hHb.symm
  have hsum : (weightSubst N D G).natDegree + (weightSubst N D H).natDegree ≤ D * N := by
    rw [← natDegree_mul (fun h => hGt (by rw [h, coeff_zero]))
      (fun h => hHt (by rw [h, coeff_zero])), ← map_mul,
      ← hGH]
    exact hΨF
  have h00 : (G.coeff 0).natDegree + (H.coeff 0).natDegree = D := by
    have hc : G.coeff 0 * H.coeff 0 = -P := by
      rw [← mul_coeff_zero, ← hGH, hF0]
    have hne : G.coeff 0 * H.coeff 0 ≠ 0 := by rw [hc]; exact neg_ne_zero.mpr hP0
    rw [← natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), hc, natDegree_neg]
  have e1 : N * (G.coeff 0).natDegree + N * (H.coeff 0).natDegree = D * N := by
    rw [← mul_add, h00, mul_comm]
  have e2 : D * G.natDegree + D * H.natDegree = D * N := by rw [← mul_add, hrs]
  have hG1 := hlow G
  have hH1 := hlow H
  have hG2 := le_natDegree_of_ne_zero hGt
  have hH2 := le_natDegree_of_ne_zero hHt
  have key : N * (G.coeff 0).natDegree = D * G.natDegree := by linarith
  have hcop : N.Coprime D := by
    refine Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h => ?_)
    have := Nat.le_of_dvd (by omega) h
    omega
  have hdvd : N ∣ G.natDegree := hcop.dvd_mul_left.mp ⟨_, key.symm⟩
  have := Nat.le_of_dvd (by omega) hdvd
  omega

end MetroArtinSchreier

/-- **The twisted Artin–Schreier polynomial is irreducible** (draft §3, `metrodisks.tex`
l.174–178). Let `k` be a field of characteristic `p`, and `K = k(t)` with `t` transcendental over
`k`. For `e ∈ k` nonzero, `P ∈ k[X]` with `1 ≤ deg P < p` and `m ≥ 0`, the polynomial
`e (X^p − X)^{p^m} − P(t)` is irreducible over `K`.

By Gauss's lemma it suffices to work over `k[t]`. Put `N = p^{m+1}` and `D = deg P`, coprime. In a
factorization `G H` with `0 < deg G = r < N`, the weighted degree (`D` on `X`, `N` on `t`) is
additive and is `D N` for the product, while that of `G` is at least `N deg G(0)` and `D r`, and
similarly for `H`; so `N deg G(0) = D r`, forcing `N ∣ r`. -/
theorem irreducible_artinSchreier_twist {k K : Type*} [Field k] [Field K] [Algebra k K]
    (p : ℕ) [Fact p.Prime] [CharP k p] {t : K} (htr : Transcendental k t)
    (hgen : IntermediateField.adjoin k {t} = ⊤) {e : k} (he : e ≠ 0) (P : k[X])
    (hd1 : 1 ≤ P.natDegree) (hdp : P.natDegree < p) (m : ℕ) :
    Irreducible (C (algebraMap k K e) * (X ^ p - X) ^ (p ^ m) - C (aeval t P)) := by
  let _ : Algebra k[X] K := (aeval t).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap k[X] K) := transcendental_iff_injective.mp htr
  have : FaithfulSMul k[X] K := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsFractionRing k[X] K := IsFractionRing.of_field _ _ fun z => by
    have hz : z ∈ IntermediateField.adjoin k {t} := hgen ▸ IntermediateField.mem_top
    exact (IntermediateField.mem_adjoin_simple_iff (F := k) z).mp hz
  have hirr := MetroArtinSchreier.irreducible_twist p e P m he hd1 hdp
  obtain ⟨hnat, hlc⟩ := MetroArtinSchreier.natDegree_leadingCoeff_twist p e P m he
  have hprim : (C (C e) * (X ^ p - X) ^ (p ^ m) - C P : k[X][X]).IsPrimitive := fun r hr =>
    isUnit_of_dvd_unit ((C_dvd_iff_dvd_coeff _ _).mp hr _)
      (by rw [← leadingCoeff, hlc]; exact isUnit_C.mpr he.isUnit)
  have hmap := (hprim.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hirr
  convert hmap using 1
  simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, RingHom.algebraMap_toAlgebra]

end SectionConjecture
