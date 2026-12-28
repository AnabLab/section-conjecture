import SectionConjecture.Phase2.NodeAnnulusLaurent

/-!
# The absolute value of a unit on a node annulus

For §4, `lem:annular-unit`, of *The p-adic section conjecture*, first exclude
roots of a polynomial by testing on small Gauss circles. A sufficiently close
Laurent approximation then gives a monomial on each closed interval. At a
radius independent of constant values, the exponent is unique.
-/

set_option autoImplicit false

namespace SectionConjecture.Phase2.NodeAnnulus

open Polynomial
open scoped IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K]
    {W U V : ValuationSubring L} {t z : L} {α η : K} {ℓ : ℕ}

private theorem exists_radius (D : IsCyclicCover W t z α η ℓ)
    (hr : IsCoatom V) (hc : SameConst K W V) {x : L} (hx : V.valuation x < 1) :
    ∃ r : K, W.valuation (algebraMap K L r) < 1 ∧
      V.valuation x < V.valuation (algebraMap K L r) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_valuation_of_isCoatom hr hx
    ((_root_.map_ne_zero (algebraMap K L)).mpr D.ne_zero)
  have hn0 : 0 < n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hn
    exact hn.not_ge ((hc.isEquiv.lt_one_iff_lt_one).mpr D.lt_one).le
  obtain ⟨r, hr'⟩ := IsAlgClosed.exists_pow_nat_eq α hn0
  refine ⟨r, lt_of_pow_lt_pow_left₀ n zero_le ?_, lt_of_pow_lt_pow_left₀ n zero_le ?_⟩
  · rw [← map_pow, ← map_pow, hr', one_pow]
    exact D.lt_one
  · rw [← map_pow, ← map_pow, ← map_pow, hr', map_pow]
    exact hn

private theorem exists_interval (D : IsCyclicCover W t z α η ℓ)
    (hV : V ∈ annulus W t z α η) :
    ∃ a b : K, W.valuation (algebraMap K L α) < W.valuation (algebraMap K L b) ∧
      W.valuation (algebraMap K L a) < 1 ∧
      V.valuation (algebraMap K L b) ≤ V.valuation t ∧
      V.valuation t ≤ V.valuation (algebraMap K L a) := by
  obtain ⟨hr, hc, hi, ho, -⟩ := hV
  have ht := zero_le.trans_lt hi
  obtain ⟨a, ha, ha'⟩ := exists_radius D hr hc ho
  obtain ⟨d, hd, hd'⟩ := exists_radius D hr hc
    (show V.valuation (algebraMap K L α / t) < 1 by
      rw [map_div₀]; exact (div_lt_one₀ ht).mpr hi)
  have hd0 := zero_le.trans_lt hd'
  have hdW : 0 < W.valuation (algebraMap K L d) :=
    W.valuation.pos_iff.mpr (V.valuation.pos_iff.mp hd0)
  refine ⟨a, α / d, ?_, ha, ?_, ha'.le⟩
  · rw [map_div₀, map_div₀, lt_div_iff₀ hdW]
    exact mul_lt_of_lt_one_right (W.valuation.pos_iff.mpr
      ((_root_.map_ne_zero _).mpr D.ne_zero)) hd
  · rw [map_div₀, div_lt_iff₀ ht, mul_comm] at hd'
    rw [map_div₀, map_div₀, div_le_iff₀ hd0]
    exact hd'.le

/-- Two arbitrary rank-one points on a node annulus belong to a common closed
subannulus with constant radii. This allows the unit calculation of §4,
`lem:annular-unit`, on a compact interval at a time. -/
theorem exists_common_interval (D : IsCyclicCover W t z α η ℓ)
    (hU : U ∈ annulus W t z α η) (hV : V ∈ annulus W t z α η) :
    ∃ a b : K, W.valuation (algebraMap K L α) < W.valuation (algebraMap K L b) ∧
      W.valuation (algebraMap K L a) < 1 ∧
      U ∈ closedAnnulus W t z α η a b ∧ V ∈ closedAnnulus W t z α η a b := by
  obtain ⟨a, b, hb, ha, hi, ho⟩ := exists_interval D hU
  obtain ⟨a', b', hb', ha', hi', ho'⟩ := exists_interval D hV
  obtain ⟨x, hx, hout⟩ := exists_max_const W a a'
  obtain ⟨y, hy, hin⟩ := exists_min_const W b b'
  refine ⟨x, y, hy.elim (fun h ↦ h.symm ▸ hb) (fun h ↦ h.symm ▸ hb'),
    hx.elim (fun h ↦ h.symm ▸ ha) (fun h ↦ h.symm ▸ ha'), ?_, ?_⟩
  · exact ⟨hU, (hin U hU.2.1).1.trans hi, ho.trans (hout U hU.2.1).1⟩
  · exact ⟨hV, (hin V hV.2.1).2.trans hi', ho'.trans (hout V hV.2.1).2⟩


variable [IsAlgClosed L] [CharZero L] [Algebra.IsAlgebraic K⟮t⟯ L]

/-- A polynomial bounded away from zero on a closed node annulus has monomial
absolute value there. Each root is below the inner radius or above the outer
radius, since Gauss points of small radius approach any root between the two.
This is the polynomial step of §5, `prop:arbitrary-roots`, using §4,
`lem:annular-unit` of *The p-adic section conjecture* (6 October 2026). -/
theorem polynomial_monomial (D : IsCyclicCover W t z α η ℓ) {ρ₁ ρ₂ : K}
    (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L ρ₂))
    (h₁ : W.valuation (algebraMap K L ρ₁) < 1) (P : K[X]) (hP : P ≠ 0)
    (hbd : ∃ ε : K, ε ≠ 0 ∧ ∀ V ∈ closedAnnulus W t z α η ρ₁ ρ₂,
      V.valuation (algebraMap K L ε) ≤ V.valuation (aeval t P)) :
    ∃ (c : K) (n : ℕ), c ≠ 0 ∧ ∀ V ∈ closedAnnulus W t z α η ρ₁ ρ₂,
      V.valuation (aeval t P) = V.valuation (algebraMap K L c) * V.valuation t ^ n := by
  let w := W.valuation.comap (algebraMap K L)
  set S := closedAnnulus W t z α η ρ₁ ρ₂
  obtain ⟨ε, hε, hεv⟩ := hbd
  have hroot (β : K) (hβ : β ∈ P.roots) : w β < w ρ₂ ∨ w ρ₁ < w β := by
    by_contra! h
    have hβ0 : β ≠ 0 := IsCyclicCover.ne_zero_of_lt (h₂.trans_le h.1)
    obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot.mpr (isRoot_of_mem_roots hβ) : X - C β ∣ P)
    have he : aeval t P = (t - algebraMap K L β) * aeval t Q := by
      rw [hQ, map_mul, map_sub, aeval_X, aeval_C]
    obtain ⟨bt, bti⟩ := IsCyclicCover.bdd_t (t := t) (z := z) (η := η) (ρ₁ := ρ₁) h₂
    have hQmem : aeval t Q ∈ Algebra.adjoin K {t, t⁻¹} := by
      simpa only [pow_zero, one_mul] using inv_pow_mul_aeval_mem (t := t) 0 Q
    obtain ⟨A, hA, hAv⟩ := Bdd.of_mem_adjoin sameConst_of_mem bt bti hQmem
    obtain ⟨r, hr, hrv⟩ := exists_min_const W β (ε / A)
    have hr0 : r ≠ 0 := by
      rcases hr with rfl | rfl
      · exact hβ0
      · exact div_ne_zero hε hA
    have hrα (V : ValuationSubring L) (hV : SameConst K W V) :
        V.valuation (algebraMap K L (r * α)) < V.valuation (algebraMap K L r) := by
      rw [map_mul, map_mul]
      exact mul_lt_of_lt_one_right (V.valuation.pos_iff.mpr ((_root_.map_ne_zero _).mpr hr0))
        (hV.isEquiv.lt_one_iff_lt_one.mpr D.lt_one)
    have htv (V : ValuationSubring L) (hV : SameConst K W V)
        (hVt : V.valuation (t - algebraMap K L β) = V.valuation (algebraMap K L (r * α))) :
        V.valuation t = V.valuation (algebraMap K L β) :=
      V.valuation.map_eq_of_sub_lt ((hVt.trans_lt (hrα V hV)).trans_le (hrv V hV).1)
    obtain ⟨V, hV, hVt, -⟩ := D.exists_gauss_point β (mul_ne_zero hr0 D.ne_zero)
      (fun V hV hVt => by
        rw [htv V hV hVt]
        exact ⟨hV.isEquiv.lt_iff_lt.mpr (h₂.trans_le h.1),
          hV.isEquiv.lt_one_iff_lt_one.mpr (h.2.trans_lt h₁)⟩)
    have hVc := hV.2.1
    have hVS : V ∈ S := ⟨hV,
      (hVc.isEquiv.le_iff_le.mpr h.1).trans_eq (htv V hVc hVt).symm,
      (htv V hVc hVt).trans_le (hVc.isEquiv.le_iff_le.mpr h.2)⟩
    have hsmall : V.valuation (t - algebraMap K L β) < V.valuation (algebraMap K L (ε / A)) :=
      (hVt.trans_lt (hrα V hVc)).trans_le (hrv V hVc).2
    apply (hεv V hVS).not_gt
    rw [he, map_mul]
    calc
      _ ≤ V.valuation (t - algebraMap K L β) * V.valuation (algebraMap K L A) :=
        mul_le_mul_right (hAv V hVS) _
      _ < V.valuation (algebraMap K L (ε / A)) * V.valuation (algebraMap K L A) :=
        mul_lt_mul_of_pos_right hsmall (V.valuation.pos_iff.mpr ((_root_.map_ne_zero _).mpr hA))
      _ = V.valuation (algebraMap K L ε) := by rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hA]
  have hprod (s : Multiset K) (hs : ∀ β ∈ s, w β < w ρ₂ ∨ w ρ₁ < w β) :
      ∃ (c : K) (n : ℕ), c ≠ 0 ∧ ∀ V ∈ S,
        V.valuation (aeval t (s.map fun β => X - C β).prod) =
          V.valuation (algebraMap K L c) * V.valuation t ^ n := by
    induction s using Multiset.induction_on with
    | empty => exact ⟨1, 0, one_ne_zero, fun _ _ => by simp⟩
    | cons β s ih =>
      obtain ⟨c, n, hc, he⟩ := ih fun γ hγ => hs γ (by simp [hγ])
      rcases hs β (by simp) with hβ | hβ
      · refine ⟨c, n + 1, hc, fun V hV => ?_⟩
        have hlt : V.valuation (algebraMap K L β) < V.valuation t :=
          ((sameConst_of_mem V hV).isEquiv.lt_iff_lt.mpr hβ).trans_le hV.2.1
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul, map_sub, aeval_X,
          aeval_C, V.valuation.map_sub_eq_of_lt_left hlt, he V hV, pow_succ]
        ac_rfl
      · refine ⟨β * c, n, mul_ne_zero (IsCyclicCover.ne_zero_of_lt hβ) hc, fun V hV => ?_⟩
        have hlt : V.valuation t < V.valuation (algebraMap K L β) :=
          hV.2.2.trans_lt ((sameConst_of_mem V hV).isEquiv.lt_iff_lt.mpr hβ)
        rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_mul, map_sub, aeval_X,
          aeval_C, V.valuation.map_sub_eq_of_lt_right hlt, he V hV, map_mul, map_mul, mul_assoc]
  obtain ⟨c, n, hc, he⟩ := hprod P.roots hroot
  refine ⟨P.leadingCoeff * c, n, mul_ne_zero (leadingCoeff_ne_zero.mpr hP) hc, fun V hV => ?_⟩
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  rw [map_mul, map_mul, aeval_C, he V hV, map_mul, map_mul, mul_assoc]

/-- On each closed subannulus a rational function with bounded inverse and
bounded absolute value has the absolute value of a Laurent monomial.
Use §4, `lem:annular-unit`, by approximating to strictly better than the lower
bound, so that the approximation has exactly the same absolute value. -/
theorem exists_closed_monomial (D : IsCyclicCover W t z α η ℓ)
    {G : L} (hG : G ∈ K⟮t⟯⟮z⟯) (h0 : G ≠ 0)
    (hb : Bdd K (annulus W t z α η) G) (hi : Bdd K (annulus W t z α η) G⁻¹)
    {a b : K} (h₂ : W.valuation (algebraMap K L α) < W.valuation (algebraMap K L b))
    (h₁ : W.valuation (algebraMap K L a) < 1)
    (hU : U ∈ closedAnnulus W t z α η a b) :
    ∃ (c : K) (n : ℤ), c ≠ 0 ∧ ∀ V ∈ closedAnnulus W t z α η a b,
      V.valuation G = V.valuation (algebraMap K L c) * V.valuation t ^ n := by
  obtain ⟨B, hB, hBi⟩ := hi
  have hlow (V) (hV : V ∈ annulus W t z α η) :
      V.valuation (algebraMap K L B⁻¹) ≤ V.valuation G := by
    have hu := hBi V hV
    rw [map_inv₀] at hu
    rw [map_inv₀, map_inv₀]
    exact (inv_anti₀ (inv_pos.mpr (V.valuation.pos_iff.mpr h0)) hu).trans_eq (inv_inv _)
  obtain ⟨C, hC, hCv⟩ := hb
  obtain ⟨f, hf, he⟩ := D.approx_of_bdd h₂ h₁ hG ⟨C, hC, fun V hV ↦ hCv V hV.1⟩
    _ (mul_ne_zero D.ne_zero (inv_ne_zero hB))
  have heq (V) (hV : V ∈ closedAnnulus W t z α η a b) : V.valuation f = V.valuation G := by
    refine V.valuation.map_eq_of_sub_lt ?_
    rw [V.valuation.map_sub_swap]
    refine (he V hV).trans_lt (lt_of_lt_of_le ?_ (hlow V hV.1))
    rw [map_mul, map_mul]
    exact mul_lt_of_lt_one_left (V.valuation.pos_iff.mpr
      ((_root_.map_ne_zero _).mpr (inv_ne_zero hB)))
      (hV.1.2.1.isEquiv.lt_one_iff_lt_one.mpr D.lt_one)
  have ht := D.transcendental.ne_zero
  obtain ⟨N, P, hf'⟩ := exists_eq_inv_pow_mul_aeval ht hf
  have hP : P ≠ 0 := by
    intro h
    have hne := U.valuation.ne_zero_iff.mpr h0
    rw [← heq U hU, hf', h, map_zero, mul_zero, map_zero] at hne
    exact hne rfl
  have hbd (V) (hV : V ∈ closedAnnulus W t z α η a b) :
      V.valuation (algebraMap K L (b ^ N * B⁻¹)) ≤ V.valuation (aeval t P) := by
    have hP' : aeval t P = t ^ N * f := by
      rw [hf', inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht), one_mul]
    rw [hP', map_mul, map_pow, map_mul, map_mul, map_pow, map_pow, heq V hV]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le hV.2.1 _) (hlow V hV.1)
  obtain ⟨c, n, hc, hcv⟩ := polynomial_monomial D h₂ h₁ P hP
    ⟨_, mul_ne_zero (pow_ne_zero _ (IsCyclicCover.ne_zero_of_lt h₂)) (inv_ne_zero hB), hbd⟩
  refine ⟨c, (n : ℤ) - N, hc, fun V hV ↦ ?_⟩
  rw [← heq V hV, hf', map_mul, map_pow, map_inv₀, hcv V hV,
    zpow_sub₀ (V.valuation.ne_zero_iff.mpr ht), zpow_natCast, zpow_natCast,
    inv_pow, div_eq_mul_inv, mul_comm, mul_assoc]

/-- At a radius independent of the constant values, the value of an annular unit
determines both its slope and the absolute value of its leading coefficient.
Apply §4, `lem:annular-unit`, on a common closed interval with each other point. -/
theorem value_on_annulus_of_value_at (D : IsCyclicCover W t z α η ℓ)
    {G : L} (hG : G ∈ K⟮t⟯⟮z⟯) (h0 : G ≠ 0)
    (hb : Bdd K (annulus W t z α η) G) (hi : Bdd K (annulus W t z α η) G⁻¹)
    (hU : U ∈ annulus W t z α η)
    (hirr : ∀ (n : ℤ), n ≠ 0 → ∀ c : K, U.valuation t ^ n ≠ U.valuation (algebraMap K L c))
    {d : K} {j : ℤ} (hu : U.valuation G = U.valuation (algebraMap K L d) * U.valuation t ^ j) :
    ∀ V ∈ annulus W t z α η,
      V.valuation G = V.valuation (algebraMap K L d) * V.valuation t ^ j := by
  intro V hV
  obtain ⟨a, b, hb', ha, hu', hv'⟩ := exists_common_interval D hU hV
  obtain ⟨c, n, hc, hcv⟩ := exists_closed_monomial D hG h0 hb hi hb' ha hu'
  have he := (hcv U hu').symm.trans hu
  have ht := U.valuation.ne_zero_iff.mpr D.transcendental.ne_zero
  have hn : n = j := by
    by_contra h
    apply hirr (n - j) (sub_ne_zero.mpr h) (d / c)
    have hcv' := U.valuation.ne_zero_iff.mpr ((_root_.map_ne_zero (algebraMap K L)).mpr hc)
    rw [zpow_sub₀ ht, map_div₀, map_div₀, div_eq_div_iff (zpow_ne_zero _ ht) hcv',
      mul_comm _ (U.valuation _)]
    exact he
  rw [hn] at he
  have hcd := mul_right_cancel₀ (zpow_ne_zero _ ht) he
  rw [hcv V hv', hn]
  congr 1
  exact le_antisymm (hV.2.1.isEquiv.le_iff_le.mpr (hU.2.1.isEquiv.le_iff_le.mp hcd.le))
    (hV.2.1.isEquiv.le_iff_le.mpr (hU.2.1.isEquiv.le_iff_le.mp hcd.ge))
end SectionConjecture.Phase2.NodeAnnulus
