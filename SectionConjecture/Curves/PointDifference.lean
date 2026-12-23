import Belyi.CurveField.Rational
import Belyi.CurveField.Riemann
import SectionConjecture.Curves.BelyiPlaces

/-!
# A function with divisor `P − Q` forces genus zero

Let `K` be a number field and `F/K` a curve function field. If some `u ∈ F` has a single pole,
which is simple and at a rational place `Q`, then `F/K` has genus `0`
(`genus_eq_zero_of_ord_eq_neg_one`). Hence, in genus `≥ 1`, a function with divisor `P − Q`
for a rational place `Q` forces `P = Q` (`Place.eq_of_ord_eq_single_sub_single`). This is the
last step of the injectivity of the point map, draft Cor 9.4 (`cor:full`): once Kummer
theory shows that `P − Q` is principal, the two rational points agree.

The proof in genus `≥ 1` usually goes through `F = K(u)`. We avoid computing the genus of
`K(u)`. For every divisor `D` we find `D ≤ D' = m Q + div h` with `h` a polynomial in `u`,
using that `u` is integral at all places but `Q`. Then `ℓ(D') = ℓ(m Q) ≥ m + 1`, because
`1, u, …, u^m ∈ L(m Q)` are linearly independent, while `deg D' = m`. The dimension estimate
`ℓ(D') ≤ ℓ(D) + deg D' - deg D` gives Riemann's bound `ℓ(D) ≥ deg D + 1` for all `D`, so the
genus `max_D (deg D + 1 - ℓ(D))` is `0`.

This replaces `WeilCurves.FunctionField.eq_of_div_eq_single_sub_single` (lana-agents
`curves-jacobian`, `CurvesJacobian/LocAn/ThmC.lean`), which is stated over an algebraically
closed field for the `weil-curves` genus.
-/

noncomputable section

namespace SectionConjecture

open Polynomial

variable {K F : Type} [Field K] [Field F] [Algebra K F]

namespace Divisor

/-- The degree is additive. -/
theorem deg_add (D E : Divisor K F) : (D + E).deg = D.deg + E.deg :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem deg_single (P : Place K F) (n : ℤ) : deg (Finsupp.single P n) = n * P.degree :=
  Finsupp.sum_single_index (by simp)

variable [NumberField K] [CharZero F] [Belyi.CurveField.IsCurveField F]

theorem principal_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    principal (K := K) (x * y) = principal x + principal y := by
  ext P
  simp [P.ord_mul hx hy]

theorem principal_one : principal (K := K) (1 : F) = 0 := by
  ext P
  simp [Place.ord_one]

theorem principal_pow {x : F} (hx : x ≠ 0) (n : ℕ) :
    principal (K := K) (x ^ n) = n • principal x := by
  induction n with
  | zero => simp [principal_one]
  | succ n ih => rw [pow_succ, principal_mul (pow_ne_zero n hx) hx, ih, succ_nsmul]

theorem principal_prod {ι : Type*} (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, f i ≠ 0) :
    principal (K := K) (∏ i ∈ s, f i) = ∑ i ∈ s, principal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [principal_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      principal_mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

end Divisor

/-- **Genus zero from a function with a single simple rational pole.** If `u` has a simple
pole at a rational place `Q` and no other pole, then `ℓ(D) ≥ deg D + 1` for every divisor
`D`, so `F/K` has genus `0`. -/
theorem genus_eq_zero_of_ord_eq_neg_one [NumberField K] (hF : IsCurveFunctionField K F)
    {Q : Place K F} (hQ : Q.IsRational) {u : F} (hu : Q.ord u = -1)
    (hu' : ∀ R : Place K F, R ≠ Q → 0 ≤ R.ord u) : genus K F = 0 := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Belyi.CurveField.IsCurveField F := isCurveField hF
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [Q.ord_zero] at hu
    omega
  -- `u` is transcendental over `ℚ` and over `K`.
  have htQ : Transcendental ℚ u := fun h => by
    have := Q.toBelyi.ord_eq_zero_of_isAlgebraic h
    rw [Q.ord_toBelyi, hu] at this
    omega
  have htK : Transcendental K u := fun h => by
    obtain ⟨a, rfl⟩ := hF.algClosed u h
    rw [Q.ord_algebraMap] at hu
    omega
  have hmem : ∀ R : Place K F, R ≠ Q → u ∈ R.toBelyi.1 := fun R hR => .inr (hu' R hR)
  -- Polynomials in `u` have no poles outside `Q`.
  have hpoly : ∀ (p : ℚ[X]) (R : Place K F), R ≠ Q → 0 ≤ R.ord (aeval u p) := by
    intro p R hR
    by_cases h0 : aeval u p = 0
    · rw [h0, R.ord_zero]
    rw [← R.ord_toBelyi]
    exact R.toBelyi.ord_nonneg_of_mem (Belyi.CurveField.Place.aeval_mem R.toBelyi (hmem R hR) p)
  -- For each place `R ≠ Q`, a polynomial in `u` vanishing at `R`.
  have hex : ∀ R : Place K F, R ≠ Q → ∃ g : F, g ≠ 0 ∧ 0 < R.ord g ∧
      ∀ R' : Place K F, R' ≠ Q → 0 ≤ R'.ord g := by
    intro R hR
    obtain ⟨p, hp0, hpos⟩ := Belyi.CurveField.Divisor.exists_aeval_ord_pos htQ R.toBelyi (hmem R hR)
    rw [R.ord_toBelyi] at hpos
    exact ⟨aeval u p, hp0, hpos, fun R' hR' => hpoly p R' hR'⟩
  choose! g hg0 hgpos hgnn using hex
  -- `ℓ(m Q) ≥ m + 1`.
  have hli : LinearIndependent K (fun n : ℕ => u ^ n) := by
    have := (Polynomial.basisMonomials K).linearIndependent.map'
      (Polynomial.aeval u).toLinearMap
      (LinearMap.ker_eq_bot.mpr ((transcendental_iff_injective).mp htK))
    convert this using 1
    ext n
    simp [Polynomial.coe_basisMonomials]
  have hell : ∀ m : ℕ, m + 1 ≤ Divisor.ell (Finsupp.single Q (m : ℤ) : Divisor K F) := by
    intro m
    have hmemL : ∀ i : Fin (m + 1), u ^ (i : ℕ) ∈ Divisor.space (Finsupp.single Q (m : ℤ) : Divisor K F) := by
      intro i
      refine .inr fun R => ?_
      rw [← R.ord_toBelyi, Belyi.CurveField.Place.ord_pow, R.ord_toBelyi,
        Finsupp.single_apply]
      by_cases hR : Q = R
      · subst hR
        rw [ite_eq_left rfl, hu]
        have := i.isLt
        omega
      · rw [ite_eq_right hR, neg_zero]
        exact mul_nonneg (Int.natCast_nonneg _) (hu' R (Ne.symm hR))
    let v : Fin (m + 1) → Divisor.space (Finsupp.single Q (m : ℤ) : Divisor K F) := fun i => ⟨_, hmemL i⟩
    have hv : LinearIndependent K v := by
      apply LinearIndependent.of_comp (Divisor.space (Finsupp.single Q (m : ℤ) : Divisor K F)).subtype
      exact hli.comp (fun i : Fin (m + 1) => (i : ℕ)) Fin.val_injective
    simpa [Divisor.ell] using hv.fintype_card_le_finrank
  -- Riemann's bound `ℓ(D) ≥ deg D + 1`.
  have hbound : ∀ D : Divisor K F, D.deg + 1 ≤ D.ell := by
    intro D
    classical
    set S := D.support.erase Q
    set h : F := ∏ R ∈ S, g R ^ (D R).toNat
    have hS : ∀ R ∈ S, R ≠ Q := fun R hR => Finset.ne_of_mem_erase hR
    have hfac0 : ∀ R ∈ S, g R ^ (D R).toNat ≠ 0 := fun R hR => pow_ne_zero _ (hg0 R (hS R hR))
    have hh0 : h ≠ 0 := Finset.prod_ne_zero_iff.mpr hfac0
    have hordh : ∀ R' : Place K F,
        R'.ord h = ∑ R ∈ S, ((D R).toNat : ℤ) * R'.ord (g R) := by
      intro R'
      have := congrArg (fun E : Divisor K F => E R') (Divisor.principal_prod (K := K) S _ hfac0)
      simp only [Divisor.principal_apply, Finsupp.finsetSum_apply] at this
      rw [this]
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [← Divisor.principal_apply (K := K), Divisor.principal_pow (hg0 R (hS R hR)),
        Finsupp.smul_apply, Divisor.principal_apply, nsmul_eq_mul]
    set m : ℕ := (D Q - Q.ord h).toNat
    set D' : Divisor K F := Finsupp.single Q (m : ℤ) + Divisor.principal h
    have hle : D ≤ D' := by
      intro R
      simp only [D', Finsupp.add_apply, Divisor.principal_apply, Finsupp.single_apply]
      by_cases hRQ : Q = R
      · subst hRQ
        rw [ite_eq_left rfl]
        have := Int.self_le_toNat (D Q - Q.ord h)
        omega
      · rw [ite_eq_right hRQ, zero_add, hordh]
        have hnn : ∀ R'' ∈ S, 0 ≤ ((D R'').toNat : ℤ) * R.ord (g R'') := fun R'' hR'' =>
          mul_nonneg (Int.natCast_nonneg _) (hgnn R'' (hS R'' hR'') R (Ne.symm hRQ))
        by_cases hRS : R ∈ S
        · have h1 := Finset.single_le_sum hnn hRS
          have h2 : (D R) ≤ ((D R).toNat : ℤ) * R.ord (g R) := by
            have h3 := hgpos R (hS R hRS)
            have h4 := Int.self_le_toNat (D R)
            nlinarith [Int.natCast_nonneg (D R).toNat]
          linarith
        · have hDR : D R = 0 := by
            by_contra hne
            exact hRS (Finset.mem_erase.mpr ⟨Ne.symm hRQ, Finsupp.mem_support_iff.mpr hne⟩)
          rw [hDR]
          exact Finset.sum_nonneg hnn
    have hdeg : D'.deg = m := by
      rw [Divisor.deg_add, Divisor.deg_single, Divisor.deg_principal, hQ]
      push_cast
      ring
    have hellD' : D'.ell = Divisor.ell (Finsupp.single Q (m : ℤ) : Divisor K F) :=
      Divisor.ell_add_principal _ hh0
    have h1 := Divisor.ell_le_of_le hle
    have h2 := hell m
    rw [hellD', hdeg] at h1
    have h3 : ((m : ℤ) + 1) ≤ (Divisor.ell (Finsupp.single Q (m : ℤ) : Divisor K F) : ℤ) := by exact_mod_cast h2
    linarith
  -- Hence the genus vanishes.
  have hzero : (fun D : Divisor K F => (D.deg + 1 - (D.ell : ℤ)).toNat) = fun _ => 0 := by
    funext D
    have := hbound D
    omega
  rw [genus, hzero, ciSup_const]

open scoped Classical in
/-- **A function with divisor `P − Q` forces `P = Q` in positive genus.** Let `Q` be a rational
place and `u ∈ F` with `ord_R u = [R = P] - [R = Q]` for all places `R` (that is,
`div u = P - Q`). If the genus of `F/K` is not `0`, then `P = Q`. -/
theorem Place.eq_of_ord_eq_single_sub_single [NumberField K] (hF : IsCurveFunctionField K F)
    (hg : genus K F ≠ 0) {P Q : Place K F} (hQ : Q.IsRational) {u : F}
    (hu : ∀ R : Place K F, R.ord u = (if R = P then 1 else 0) - (if R = Q then 1 else 0)) :
    P = Q := by
  by_contra hPQ
  refine hg (genus_eq_zero_of_ord_eq_neg_one hF hQ (u := u) ?_ fun R hR => ?_)
  · rw [hu, ite_eq_right (Ne.symm hPQ), ite_eq_left rfl]
    rfl
  · rw [hu, ite_eq_right hR]
    split_ifs <;> omega

end SectionConjecture
