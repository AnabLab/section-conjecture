import SectionConjecture.PartI.AbelKummer
import SectionConjecture.Standard.PairingSupport
import SectionConjecture.Standard.PicardDivisible
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import SectionConjecture.Standard.WeilPairingCover

/-!
# The Weil pairing on the `n`-torsion of `Pic⁰` of a function field

Let `F` be a function field over an algebraically closed field `k` (`TauCeti.IsFunctionField k F`)
and `n` a natural number with `n ≠ 0` in `k`. For classes `x, y ∈ Pic⁰(F)[n]`, choose degree-zero
divisors `D, E` with classes `x, y` and disjoint supports, and functions `f, g` with
`div f = n • D` and `div g = n • E`. The **Weil pairing** is

`e_n(x, y) = f(E) / g(D) ∈ μ_n(k)`,

with `f(E) = ∏ f(P)^{E(P)}` (TauCeti's `Divisor.eval`). This is the divisor-theoretic form of the
Weil pairing (E. W. Howe, *The Weil pairing and the Hilbert symbol*, Math. Ann. 305 (1996),
387–392, Theorem 1). The value is an `n`-th root of unity, and it
does not depend on the choices; both facts are Weil reciprocity (`eval_principal_comm`,
`PartI/WeilReciprocity.lean`). The value on any admissible choice is `weilPairing_eq`.

The pairing `weilPairing hF n : Pic⁰(F)[n] →+ Pic⁰(F)[n] →+ μ_n(k)` is step WP (#700) of the plan
for the proof of Theorem 5.1, for `F` the function field of `X_{K̄}`. Through the Abel–Jacobi
identification `Pic⁰(K̄(X)) ≅ J(K̄)` it gives the Weil pairing on `J[n]` and on `T_pJ`, which local
duality, `eq:pt` (`splitglobal.tex` l.348–376) and Lemma 5.3 (`lem:kcost`) use.

## Main results

* `weilPairing hF n`: the pairing, and `weilPairing_eq`, its value on admissible data;
* `weilPairing_mul_left`: `e_{mn}(x, y) = e_n(m • x, y)`;
* `weilPairing_transport`: equivariance under semilinear automorphisms of `k ⊆ F`, so under
  `Gal(K̄/K)` acting on `K̄(X)`;
* `weilPairing_self` (alternating), from Weil reciprocity in its general form,
  `prod_tameSymbol_eq_one` (the tame symbols of two functions multiply to `1`), proved by
  approximation and the Steinberg relation;
* `weilPairing_nondegenerate`, from Weil reciprocity on a Kummer cover and divisibility of `Pic⁰`.

The divisors, principal divisors, evaluation, moving lemma and `Pic⁰(F) = (degreeClass hF).ker` are
TauCeti's (`FieldTheory/FunctionField/Divisor`). The divisor computations follow
`PartI/AbelKummer.lean`.
-/

namespace SectionConjecture.WeilPairing

open TauCeti TauCeti.Divisor AbelKummer

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
  (hF : TauCeti.IsFunctionField k F)

/-- The degree-zero divisor class group `Pic⁰(F)`. -/
abbrev Pic0 : Type := (degreeClass hF).ker

/-- The class in `Pic⁰(F)` of a degree-zero divisor. -/
noncomputable def cls (D : TauCeti.Divisor k F) (hD : degree D = 0) : Pic0 hF :=
  degreeZeroClassHom hF ⟨D, hD⟩

variable {hF}

section Divisors

/-- Over an algebraically closed field every place is rational. -/
theorem degree_place (hF : TauCeti.IsFunctionField k F) (P : TauCeti.Place k F) :
    P.degree = 1 :=
  P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF

omit [IsAlgClosed k] in
theorem cls_add {D E : TauCeti.Divisor k F} (hD : degree D = 0) (hE : degree E = 0) :
    cls hF (D + E) (by rw [degree_add, hD, hE, add_zero]) = cls hF D hD + cls hF E hE :=
  map_add (degreeZeroClassHom hF) ⟨D, hD⟩ ⟨E, hE⟩

omit [IsAlgClosed k] in
theorem cls_zsmul (m : ℤ) {D : TauCeti.Divisor k F} (hD : degree D = 0) :
    cls hF (m • D) (by rw [degree_zsmul, hD, mul_zero]) = m • cls hF D hD :=
  map_zsmul (degreeZeroClassHom hF) m ⟨D, hD⟩

omit [IsAlgClosed k] in
/-- Two degree-zero divisors have the same class exactly when they differ by a principal
divisor. -/
theorem cls_eq_cls_iff {D E : TauCeti.Divisor k F} (hD : degree D = 0) (hE : degree E = 0) :
    cls hF D hD = cls hF E hE ↔ ∃ h : Fˣ, principal hF h = E - D := by
  rw [cls, cls, eq_comm, ← sub_eq_zero, ← map_sub, degreeZeroClassHom_eq_zero_iff]
  rfl

omit [IsAlgClosed k] in
/-- A degree-zero divisor whose class is killed by `n` has `n • D` principal. -/
theorem exists_principal_eq_nsmul {D : TauCeti.Divisor k F} (hD : degree D = 0) {n : ℕ}
    (h : n • cls hF D hD = 0) : ∃ f : Fˣ, principal hF f = (n : ℤ) • D := by
  have h' : cls hF ((n : ℤ) • D) (by rw [degree_zsmul, hD, mul_zero]) = 0 := by
    rw [cls_zsmul _ hD, natCast_zsmul, h]
  exact (degreeZeroClassHom_eq_zero_iff hF).mp h'

omit [IsAlgClosed k] in
/-- Every class of `Pic⁰(F)` has a representative avoiding a given finite set of places. -/
theorem exists_cls_eq (x : Pic0 hF) (s : Finset (TauCeti.Place k F)) :
    ∃ (D : TauCeti.Divisor k F) (hD : degree D = 0), cls hF D hD = x ∧ Disjoint D.support s := by
  obtain ⟨⟨D₀, hD₀⟩, rfl⟩ := degreeZeroClassHom_surjective hF x
  obtain ⟨D, hlin, hdisj⟩ := exists_linearlyEquivalent_disjoint_support hF D₀ s
  have hD : degree D = 0 := (degree_eq_of_linearlyEquivalent hF hlin).symm.trans hD₀
  refine ⟨D, hD, ?_, hdisj⟩
  obtain ⟨z, hz⟩ := (linearlyEquivalent_iff hF).mp hlin
  exact ((cls_eq_cls_iff hD₀ hD).mpr ⟨z⁻¹, by rw [principal_inv, hz, neg_sub]⟩).symm

/-- **Standard result.** `Pic⁰(F)` is divisible: for `m ≠ 0`, every class of `Pic⁰(F)` is `m`
times a class. Let `J` be the Jacobian of the smooth projective curve `C` with function field `F`.
Since `k` is algebraically closed, `J(k) = Pic⁰(C) = Pic⁰(F)`: J. S. Milne, *Jacobian
Varieties* (in *Arithmetic Geometry*, Springer, 1986), Theorem 1.1. Multiplication by `m` on an
abelian variety is an isogeny, so it is onto on points over an algebraically closed field:
J. S. Milne, *Abelian Varieties* (v2.00, 2008), Theorem 7.2; D. Mumford, *Abelian Varieties*,
§4, Application 2. In genus `0`, `Pic⁰(F) = 0`.

Searched Mathlib, TauCeti and openai/math: TauCeti's divisor theory of function fields has no
Jacobian and nothing on divisibility of `Pic⁰`; openai/math's abelian varieties are not linked to
function fields. -/
theorem exists_nsmul_eq (hF : TauCeti.IsFunctionField k F) {m : ℕ} (hm : m ≠ 0) (x : Pic0 hF) :
    ∃ y : Pic0 hF, m • y = x := by
  obtain ⟨⟨D, hD⟩, rfl⟩ := degreeZeroClassHom_surjective hF x
  obtain ⟨E, hE, f, hf⟩ := PicardDivisible.exists_principal_eq_sub_nsmul hF hm D hD
  refine ⟨cls hF E hE, ?_⟩
  rw [← natCast_zsmul, ← cls_zsmul]
  exact (cls_eq_cls_iff _ hD).mpr ⟨f, hf⟩

omit [IsAlgClosed k] in
theorem support_zsmul {m : ℤ} (hm : m ≠ 0) (D : TauCeti.Divisor k F) :
    (m • D).support = D.support :=
  Finsupp.support_smul_eq hm

omit [IsAlgClosed k] in
/-- `f` is a unit along `E` when `div f` is a nonzero multiple of a divisor disjoint from `E`. -/
theorem isUnitAtSupport_of_disjoint {m : ℤ} (hm : m ≠ 0) {D E : TauCeti.Divisor k F} {f : Fˣ}
    (hf : principal hF f = m • D) (h : Disjoint E.support D.support) :
    IsUnitAtSupport E f := by
  rw [isUnitAtSupport_iff_disjoint hF, hf, support_zsmul hm]
  exact h

/-- A constant has value `1` on a degree-zero divisor. -/
theorem eval_const_mul (hF : TauCeti.IsFunctionField k F) {E : TauCeti.Divisor k F}
    (hE : degree E = 0) {f : Fˣ} (hf : IsUnitAtSupport E f) (c : kˣ) :
    eval E (Units.map (algebraMap k F : k →* F) c * f) = eval E f := by
  have hc : IsUnitAtSupport E (Units.map (algebraMap k F : k →* F) c) :=
    isUnitAtSupport_iff.2 fun P _ ↦ P.ord_algebraMap (c : k)
  rw [eval_mul hc hf, eval_algebraMap (degree_place hF), hE, zpow_zero,
    one_mul]

end Divisors

/-! ### The tame symbol and Weil reciprocity in general form -/

section Tame

omit [IsAlgClosed k] in
/-- The **tame symbol** `(f, g)_P = (-1)^{v_P(f) v_P(g)} (f^{v_P(g)} / g^{v_P(f)})(P)`. The
function `f^{v_P(g)} / g^{v_P(f)}` has order `0` at `P`, and `P.normResidueOrOne` is its value
there (the norm from the residue field, which is `k` itself when `k` is algebraically closed). -/
noncomputable def tameSymbol (P : TauCeti.Place k F) (f g : Fˣ) : kˣ :=
  (-1) ^ (P.ord (f : F) * P.ord (g : F)) *
    P.normResidueOrOne (f ^ P.ord (g : F) / g ^ P.ord (f : F))

omit [IsAlgClosed k] in
theorem tameSymbol_of_ord_eq_zero {P : TauCeti.Place k F} {f g : Fˣ} (hf : P.ord (f : F) = 0)
    (hg : P.ord (g : F) = 0) : tameSymbol P f g = 1 := by
  simp [tameSymbol, hf, hg]

section

omit [IsAlgClosed k]

private theorem ord_tameArgument (P : TauCeti.Place k F) (f g : Fˣ) :
    P.ord ((f ^ P.ord (g : F) / g ^ P.ord (f : F) : Fˣ) : F) = 0 := by
  rw [Units.val_div_eq_div_val, P.ord_div (Units.ne_zero _) (Units.ne_zero _)]
  simp only [Units.val_zpow_eq_zpow_val, P.ord_zpow]
  ring

private theorem tameSymbol_mul_left (P : TauCeti.Place k F) (f g z : Fˣ) :
    tameSymbol P (f * g) z = tameSymbol P f z * tameSymbol P g z := by
  have hord : P.ord ((f * g : Fˣ) : F) = P.ord (f : F) + P.ord (g : F) :=
    P.ord_mul f.ne_zero g.ne_zero
  have harg : (f * g) ^ P.ord (z : F) / z ^ (P.ord (f : F) + P.ord (g : F)) =
      (f ^ P.ord (z : F) / z ^ P.ord (f : F)) * (g ^ P.ord (z : F) / z ^ P.ord (g : F)) := by
    rw [mul_zpow, zpow_add, div_mul_div_comm]
  rw [tameSymbol, tameSymbol, tameSymbol, hord, add_mul, zpow_add, harg,
    TauCeti.Place.normResidueOrOne_mul (ord_tameArgument P f z) (ord_tameArgument P g z)]
  ac_rfl

private theorem tameSymbol_swap (P : TauCeti.Place k F) (f g : Fˣ) :
    tameSymbol P g f = (tameSymbol P f g)⁻¹ := by
  rw [tameSymbol, tameSymbol, mul_comm (P.ord (g : F)) (P.ord (f : F)), ← inv_div,
    TauCeti.Place.normResidueOrOne_inv, mul_inv_rev, ← inv_zpow]
  have hs : (-1 : kˣ)⁻¹ = -1 := Units.ext (by simp)
  rw [hs, mul_comm]

open scoped Classical in
/-- The product of the tame symbols over the combined support of the two principal divisors. -/
noncomputable def tameProduct (hF : TauCeti.IsFunctionField k F) (f g : Fˣ) : kˣ :=
  ∏ P ∈ (principal hF f).support ∪ (principal hF g).support, tameSymbol P f g

open scoped Classical in
private theorem tameProduct_eq_prod_of_subset (hF : TauCeti.IsFunctionField k F) (f g : Fˣ)
    {T : Finset (TauCeti.Place k F)}
    (hT : (principal hF f).support ∪ (principal hF g).support ⊆ T) :
    tameProduct hF f g = ∏ P ∈ T, tameSymbol P f g := by
  rw [tameProduct]
  refine Finset.prod_subset hT fun P _ hP ↦ tameSymbol_of_ord_eq_zero ?_ ?_
  · exact not_not.mp fun hf ↦ hP (Finset.mem_union_left _ ((mem_support_principal_iff hF).2 hf))
  · exact not_not.mp fun hg ↦ hP (Finset.mem_union_right _ ((mem_support_principal_iff hF).2 hg))

/-- Multiplication of functions in the first argument multiplies the tame products. -/
theorem tameProduct_mul_left (hF : TauCeti.IsFunctionField k F) (f g z : Fˣ) :
    tameProduct hF (f * g) z = tameProduct hF f z * tameProduct hF g z := by
  classical
  let T := ((principal hF f).support ∪ (principal hF g).support) ∪ (principal hF z).support
  have hf : (principal hF f).support ∪ (principal hF z).support ⊆ T :=
    Finset.union_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      Finset.subset_union_right
  have hg : (principal hF g).support ∪ (principal hF z).support ⊆ T :=
    Finset.union_subset (Finset.subset_union_right.trans Finset.subset_union_left)
      Finset.subset_union_right
  have hfg : (principal hF (f * g)).support ∪ (principal hF z).support ⊆ T := by
    rw [principal_mul]
    exact Finset.union_subset (Finsupp.support_add.trans Finset.subset_union_left)
      Finset.subset_union_right
  rw [tameProduct_eq_prod_of_subset hF (f * g) z hfg, tameProduct_eq_prod_of_subset hF f z hf,
    tameProduct_eq_prod_of_subset hF g z hg, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun P _ ↦ tameSymbol_mul_left P f g z

/-- Interchanging the arguments inverts the tame product. -/
theorem tameProduct_swap (hF : TauCeti.IsFunctionField k F) (f g : Fˣ) :
    tameProduct hF g f = (tameProduct hF f g)⁻¹ := by
  classical
  rw [tameProduct, tameProduct, Finset.union_comm (principal hF g).support,
    ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun P _ ↦ tameSymbol_swap P f g

/-- For functions with disjoint divisors, the tame product is one by Weil reciprocity
for evaluations on disjoint principal divisors. -/
theorem tameProduct_of_disjoint [IsAlgClosed k] (hF : TauCeti.IsFunctionField k F) {f g : Fˣ}
    (hd : Disjoint (principal hF f).support (principal hF g).support) :
    tameProduct hF f g = 1 := by
  classical
  have hf : (∏ P ∈ (principal hF f).support, tameSymbol P f g) =
      (eval (principal hF f) g)⁻¹ := by
    rw [WeilReciprocity.eval_principal_eq_prod hF f g (Finset.Subset.rfl), ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun P hP ↦ ?_
    have hg₀ : P.ord (g : F) = 0 :=
      not_not.mp ((mem_support_principal_iff hF).not.mp (Finset.disjoint_left.mp hd hP))
    simp [tameSymbol, hg₀]
  have hg : (∏ P ∈ (principal hF g).support, tameSymbol P f g) =
      eval (principal hF g) f := by
    rw [WeilReciprocity.eval_principal_eq_prod hF g f (Finset.Subset.rfl)]
    refine Finset.prod_congr rfl fun P hP ↦ ?_
    have hf₀ : P.ord (f : F) = 0 :=
      not_not.mp ((mem_support_principal_iff hF).not.mp (Finset.disjoint_left.mp hd.symm hP))
    simp [tameSymbol, hf₀]
  rw [tameProduct, Finset.prod_union hd, hf, hg, WeilReciprocity.eval_principal_comm hF hd,
    inv_mul_cancel]

/-- The product of local symbols is multiplicative in each variable. -/
private theorem exists_tameProductHom (hF : TauCeti.IsFunctionField k F) :
    ∃ B : Fˣ →* Fˣ →* kˣ, ∀ f g, B f g = tameProduct hF f g := by
  have hone (z : Fˣ) : tameProduct hF 1 z = 1 := by
    have e := tameProduct_mul_left hF 1 1 z
    rw [one_mul] at e
    exact (mul_left_cancel (a := tameProduct hF 1 z) ((mul_one _).trans e)).symm
  let t (f : Fˣ) : Fˣ →* kˣ :=
    { toFun := tameProduct hF f
      map_one' := by rw [tameProduct_swap, hone, inv_one]
      map_mul' := fun g z ↦ by
        rw [tameProduct_swap hF (g * z) f, tameProduct_mul_left, mul_inv,
          tameProduct_swap hF f g, tameProduct_swap hF f z, inv_inv, inv_inv] }
  exact ⟨{ toFun := t
           map_one' := MonoidHom.ext hone
           map_mul' := fun f g ↦ MonoidHom.ext (tameProduct_mul_left hF f g) }, fun _ _ ↦ rfl⟩

/-- At a zero or pole of `f`, the order of `1-f` is the minimum of the orders
of the two summands. -/
theorem ord_one_sub_of_ne_zero (P : TauCeti.Place k F) (f g : Fˣ)
    (he : (g : F) = 1 - (f : F)) (hf : P.ord (f : F) ≠ 0) :
    P.ord (g : F) = min 0 (P.ord (f : F)) := by
  have h : P.ord 1 ≠ P.ord (-(f : F)) := by
    simpa only [P.ord_one, P.ord_neg] using hf.symm
  rw [he, sub_eq_add_neg, P.ord_add_eq_min_of_ord_ne one_ne_zero (neg_ne_zero.mpr f.ne_zero) h,
    P.ord_one, P.ord_neg]

private theorem normResidueOrOne_one_sub_of_ord_pos (P : TauCeti.Place k F) (hP : P.degree = 1)
    (f g : Fˣ) (he : (g : F) = 1 - (f : F)) (hf : 0 < P.ord (f : F)) :
    P.normResidueOrOne g = 1 := by
  have hsub : (g : F) - algebraMap k F ((1 : kˣ) : k) = -(f : F) := by
    rw [he, Units.val_one, map_one]
    ring
  refine (WeilReciprocity.normResidueOrOne_eq_of_valuation_sub_lt_one hP (c := (1 : kˣ)) ?_).2
  rw [hsub, Valuation.map_neg]
  exact (P.valuation_lt_one_iff_ord_pos f.ne_zero).mpr hf

end

/-- The tame symbol satisfies the Steinberg relation `(f, 1-f)_P = 1`. -/
theorem tameSymbol_one_sub (hF : TauCeti.IsFunctionField k F) (P : TauCeti.Place k F) (f g : Fˣ)
    (he : (g : F) = 1 - (f : F)) : tameSymbol P f g = 1 := by
  have hP : P.degree = 1 := degree_place hF P
  rcases lt_trichotomy (P.ord (f : F)) 0 with hf | hf | hf
  · have hg := ord_one_sub_of_ne_zero P f g he hf.ne
    rw [min_eq_right hf.le] at hg
    let q := g / f
    have hsub : (q : F) - algebraMap k F ((-1 : kˣ) : k) = (f : F)⁻¹ := by
      change ((g / f : Fˣ) : F) - algebraMap k F ((-1 : kˣ) : k) = (f : F)⁻¹
      rw [Units.val_div_eq_div_val]
      simp [he, sub_div, f.ne_zero]
    have hq : P.normResidueOrOne q = -1 := by
      refine (WeilReciprocity.normResidueOrOne_eq_of_valuation_sub_lt_one hP (c := (-1 : kˣ)) ?_).2
      rw [hsub, P.valuation_lt_one_iff_ord_pos (inv_ne_zero f.ne_zero), P.ord_inv]
      exact neg_pos.mpr hf
    have hfun : f ^ P.ord (g : F) / g ^ P.ord (f : F) = q ^ (-P.ord (f : F)) := by
      dsimp only [q]
      rw [hg, zpow_neg, div_zpow, inv_div]
    rw [tameSymbol, hfun, hg, TauCeti.Place.normResidueOrOne_zpow, hq, ← zpow_add]
    have hev : Even (P.ord (f : F) * P.ord (f : F) + -P.ord (f : F)) := by
      rw [← sub_eq_add_neg, ← mul_sub_one]
      exact Int.even_mul_pred_self _
    exact hev.neg_one_zpow
  · have hg : 0 ≤ P.ord (g : F) := by
      apply P.mem_integers_iff_ord_nonneg.mp
      rw [he]
      exact sub_mem (one_mem _) (P.mem_integers_iff_ord_nonneg.mpr hf.ge)
    by_cases hg0 : P.ord (g : F) = 0
    · simp [tameSymbol, hf, hg0]
    · have hswap : (f : F) = 1 - (g : F) := by rw [he, sub_sub_cancel]
      have hres := normResidueOrOne_one_sub_of_ord_pos P hP g f hswap
        (lt_of_le_of_ne hg (Ne.symm hg0))
      simp only [tameSymbol, hf, zero_mul, zpow_zero, one_mul, div_one,
        TauCeti.Place.normResidueOrOne_zpow, hres, one_zpow]
  · have hg := ord_one_sub_of_ne_zero P f g he hf.ne'
    rw [min_eq_left hf.le] at hg
    have hres := normResidueOrOne_one_sub_of_ord_pos P hP f g he hf
    simp only [tameSymbol, hg, mul_zero, zpow_zero, one_mul, one_div,
      TauCeti.Place.normResidueOrOne_inv, TauCeti.Place.normResidueOrOne_zpow, hres, one_zpow, inv_one]

private theorem tameProduct_of_single_poles (hF : TauCeti.IsFunctionField k F)
    (N : ℕ) (hpole : ∀ (P : TauCeti.Place k F) (n : ℕ), N ≤ n →
      ∃ x : F, x ≠ 0 ∧ P.ord x = -(n : ℤ) ∧ ∀ Q : TauCeti.Place k F, Q ≠ P → 0 ≤ Q.ord x)
    (f g : Fˣ) : tameProduct hF f g = 1 := by
  obtain ⟨B, hB⟩ := exists_tameProductHom hF
  rw [← hB]
  apply pairing_eq_one_of_large_equal_poles hF B
  · intro a b hab
    rw [hB]
    exact tameProduct_of_disjoint hF hab
  intro P
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨x, hx, hxP, hQ⟩ := hpole P n (by omega)
  have hy : 1 - x ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, P.ord_one] at hxP
    omega
  let a := Units.mk0 x hx
  let b := Units.mk0 (1 - x) hy
  refine ⟨a, b, hxP, ?_, ?_, ?_⟩
  · have ha : P.ord (a : F) = -(n : ℤ) := hxP
    rw [ord_one_sub_of_ne_zero P a b rfl (by omega), ha, min_eq_right (by omega)]
  · intro Q hne
    have h : 0 ≤ Q.ord (a : F) := hQ Q hne
    exact or_iff_not_imp_left.mpr fun h' ↦
      (ord_one_sub_of_ne_zero Q a b rfl h').trans (min_eq_left h)
  · rw [hB]
    exact Finset.prod_eq_one fun Q _ ↦ tameSymbol_one_sub hF Q a b rfl

open scoped Classical in
/-- **Standard result.** Weil reciprocity in general form. For all `f, g ∈ Fˣ` the tame symbols
multiply to `1`: `∏_P (f, g)_P = 1`, the product running over the zeros and poles of `f` and `g`
(the symbol is `1` at every other place). For `div f` and `div g` disjoint this is
`f(div g) = g(div f)`, which is `WeilReciprocity.eval_principal_comm`. The tame symbol is the
local symbol of the multiplicative group and this is its reciprocity law: J.-P. Serre,
*Algebraic Groups and Class Fields*, GTM 117, Ch. III, §1 (pp. 44–46 of the French original
*Groupes algébriques et corps de classes*); also E. Arbarello, C. De Concini, V. G. Kac, *The
infinite wedge representation and the reciprocity law for algebraic curves*, Proc. Sympos.
Pure Math. 49 (1989), 171–190. -/
theorem prod_tameSymbol_eq_one (hF : TauCeti.IsFunctionField k F) (f g : Fˣ) :
    ∏ P ∈ (principal hF f).support ∪ (principal hF g).support, tameSymbol P f g = 1 := by
  have hex : IsIntegrallyClosedIn k F :=
    algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.1
      (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F))
  obtain ⟨c, hc⟩ := TauCeti.exists_forall_dim_eq_degree_add_one_sub_genus hF hex
  refine tameProduct_of_single_poles hF (c.toNat + 1) ?_ f g
  intro P n hn
  -- In the stable range the dimension increases by one at every step.
  let D : ℤ → TauCeti.Divisor k F := fun m ↦ m • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint P
  have hd (m : ℤ) : degree (D m) = m := by
    simp only [D, degree_zsmul, degree_ofPoint, degree_place hF, Nat.cast_one, mul_one]
  have h₀ := hc (D (n - 1 : ℤ)) (by rw [hd]; omega)
  have h₁ := hc (D n) (by rw [hd]; omega)
  rw [hd] at h₀ h₁
  have hnot : ¬riemannRochSpace (D n) ≤ riemannRochSpace (D (n - 1 : ℤ)) := by
    intro hle
    let _ := finiteDimensional_riemannRochSpace hF (D (n - 1 : ℤ))
    have hdim : dim (D n) ≤ dim (D (n - 1 : ℤ)) := Submodule.finrank_mono hle
    omega
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp hnot
  have hx0 : x ≠ 0 := fun h ↦ hx' (h ▸ Submodule.zero_mem _)
  have hxD := (mem_riemannRochSpace_zsmul_ofPoint_iff (P := P) (n := n) hx0).mp hx
  refine ⟨x, hx0, ?_, hxD.2⟩
  have hlt : ¬ -(n - 1 : ℤ) ≤ P.ord x := fun h ↦ hx'
    ((mem_riemannRochSpace_zsmul_ofPoint_iff hx0).mpr ⟨h, hxD.2⟩)
  have := hxD.1
  omega

/-- The calculation behind `weilPairing_self`: if `div f = n • D`, `div h = E - D`, the supports
of `D` and `E` are disjoint and `deg D = 0`, then `f(E) = (f h^n)(D)`. -/
theorem eval_eq_eval_mul_zpow (hF : TauCeti.IsFunctionField k F) {n : ℕ} (hn : (n : ℤ) ≠ 0)
    {D E : TauCeti.Divisor k F} (hD : degree D = 0) (hdisj : Disjoint D.support E.support)
    {f h : Fˣ} (hf : principal hF f = (n : ℤ) • D) (hh : principal hF h = E - D) :
    eval E f = eval D (f * h ^ (n : ℤ)) := by
  classical
  have hordf (P : TauCeti.Place k F) : P.ord (f : F) = n * D P := by
    rw [← coeff_principal hF, hf]; rfl
  have hordh (P : TauCeti.Place k F) : P.ord (h : F) = E P - D P := by
    rw [← coeff_principal hF, hh]; rfl
  have hsub : (principal hF f).support ∪ (principal hF h).support ⊆ D.support ∪ E.support := by
    rw [hf, support_zsmul hn, hh]
    exact Finset.union_subset Finset.subset_union_left
      (Finsupp.support_sub.trans (Finset.union_comm _ _).subset)
  have hrec := prod_tameSymbol_eq_one hF f h
  rw [Finset.prod_subset hsub fun P _ hP ↦ tameSymbol_of_ord_eq_zero
    (by_contra fun h' ↦ hP (Finset.mem_union_left _ ((mem_support_principal_iff hF).2 h')))
    (by_contra fun h' ↦ hP (Finset.mem_union_right _ ((mem_support_principal_iff hF).2 h'))),
    Finset.prod_union hdisj] at hrec
  have hDP (P : TauCeti.Place k F) (hP : P ∈ D.support) :
      tameSymbol P f h = ((-1) ^ D P) ^ (-(n : ℤ)) *
        (P.normResidueOrOne (f * h ^ (n : ℤ)) ^ D P)⁻¹ := by
    have hE : E P = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hP)
    rw [tameSymbol, hordf, hordh, hE, zero_sub]
    have hfun : f ^ (-D P) / h ^ ((n : ℤ) * D P) = (f * h ^ (n : ℤ)) ^ (-D P) := by
      rw [mul_zpow, ← zpow_mul, div_eq_mul_inv, ← zpow_neg]
      congr 2
      ring
    have hsign : ((-1 : kˣ) ^ ((n : ℤ) * D P * -D P)) = ((-1) ^ D P) ^ (-(n : ℤ)) := by
      rw [← zpow_mul]
      have hev : Even ((n : ℤ) * D P * -D P - D P * -(n : ℤ)) := by
        have : (n : ℤ) * D P * -D P - D P * -(n : ℤ) = -((n : ℤ) * (D P * (D P - 1))) := by ring
        rw [this, even_neg]
        exact (Int.even_mul_pred_self (D P)).mul_left _
      rw [← sub_add_cancel ((n : ℤ) * D P * -D P) (D P * -(n : ℤ)), zpow_add,
        hev.neg_one_zpow, one_mul]
    rw [hfun, hsign, TauCeti.Place.normResidueOrOne_zpow]
    exact congrArg _ (zpow_neg _ _)
  have hEP (P : TauCeti.Place k F) (hP : P ∈ E.support) :
      tameSymbol P f h = P.normResidueOrOne f ^ E P := by
    have hD0 : D P = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hP)
    rw [tameSymbol, hordf, hordh, hD0, mul_zero, zero_mul, sub_zero, zpow_zero, one_mul,
      zpow_zero, div_one, TauCeti.Place.normResidueOrOne_zpow]
  have hpow (a : kˣ) (s : Finset (TauCeti.Place k F)) (c : TauCeti.Place k F → ℤ) :
      ∏ P ∈ s, a ^ c P = a ^ ∑ P ∈ s, c P := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]
  rw [Finset.prod_congr rfl hDP, Finset.prod_congr rfl hEP, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, Finset.prod_zpow, hpow] at hrec
  have hsum : ∑ P ∈ D.support, D P = 0 := by
    rw [degree_apply] at hD
    rw [← hD, Finsupp.sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [degree_place hF P, Nat.cast_one, mul_one]
  rw [hsum, zpow_zero, one_zpow, one_mul] at hrec
  rw [eval_eq_finsuppProd, eval_eq_finsuppProd, Finsupp.prod, Finsupp.prod]
  exact (eq_of_inv_mul_eq_one hrec).symm

end Tame

/-! ### The value on admissible data -/

/-- `f(E) / g(D)`. -/
noncomputable def pairVal (D E : TauCeti.Divisor k F) (f g : Fˣ) : kˣ :=
  eval E f / eval D g

variable (hF) in
/-- Admissible data for `e_n`: degree-zero divisors `D, E` with disjoint supports and functions
with `div f = n • D` and `div g = n • E`. -/
structure Admissible (n : ℕ) (D E : TauCeti.Divisor k F) (f g : Fˣ) : Prop where
  degree_left : degree D = 0
  degree_right : degree E = 0
  principal_left : principal hF f = (n : ℤ) • D
  principal_right : principal hF g = (n : ℤ) • E
  disjoint : Disjoint D.support E.support

namespace Admissible

variable {n : ℕ} {D E : TauCeti.Divisor k F} {f g : Fˣ}

omit [IsAlgClosed k] in
theorem symm (h : Admissible hF n D E f g) : Admissible hF n E D g f :=
  ⟨h.degree_right, h.degree_left, h.principal_right, h.principal_left, h.disjoint.symm⟩

end Admissible

omit [IsAlgClosed k] in
theorem pairVal_symm (D E : TauCeti.Divisor k F) (f g : Fˣ) :
    pairVal D E f g = (pairVal E D g f)⁻¹ := by
  rw [pairVal, pairVal, inv_div]

variable {n : ℕ}

/-- The value does not depend on the functions. -/
theorem pairVal_eq_of_principal_eq (hn : n ≠ 0) {D E : TauCeti.Divisor k F} {f g f' g' : Fˣ}
    (h : Admissible hF n D E f g) (hf : principal hF f' = (n : ℤ) • D)
    (hg : principal hF g' = (n : ℤ) • E) : pairVal D E f' g' = pairVal D E f g := by
  have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
  obtain ⟨c, hc⟩ := exists_units_algebraMap_mul_of_principal_eq_of_isAlgClosed hF
    (hf.trans h.principal_left.symm)
  obtain ⟨d, hd⟩ := exists_units_algebraMap_mul_of_principal_eq_of_isAlgClosed hF
    (hg.trans h.principal_right.symm)
  have hc' : f' = Units.map (algebraMap k F : k →* F) c * f := Units.ext hc
  have hd' : g' = Units.map (algebraMap k F : k →* F) d * g := Units.ext hd
  rw [pairVal, pairVal, hc', hd',
    eval_const_mul hF h.degree_right
      (isUnitAtSupport_of_disjoint hn' h.principal_left h.disjoint.symm),
    eval_const_mul hF h.degree_left (isUnitAtSupport_of_disjoint hn' h.principal_right h.disjoint)]

/-- **Moving the left divisor.** Uses Weil reciprocity. -/
theorem pairVal_eq_of_left (hn : n ≠ 0) {D D' E : TauCeti.Divisor k F} {f f' g : Fˣ}
    (h : Admissible hF n D E f g) (h' : Admissible hF n D' E f' g)
    {u : Fˣ} (hu : principal hF u = D' - D) : pairVal D' E f' g = pairVal D E f g := by
  classical
  have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
  have hsupp : Disjoint E.support (principal hF u).support := by
    rw [hu]
    refine Finset.disjoint_of_subset_right Finsupp.support_sub ?_
    exact Finset.disjoint_union_right.mpr ⟨h'.disjoint.symm, h.disjoint.symm⟩
  have huE : IsUnitAtSupport E u := (isUnitAtSupport_iff_disjoint hF E u).mpr hsupp
  have hfE : IsUnitAtSupport E f := isUnitAtSupport_of_disjoint hn' h.principal_left h.disjoint.symm
  -- replace `f'` by `f * u ^ n`
  have hfu : principal hF (f * u ^ (n : ℤ)) = (n : ℤ) • D' := by
    rw [principal_mul, principal_zpow, h.principal_left, hu, ← smul_add, add_sub_cancel]
  rw [pairVal_eq_of_principal_eq hn h' h'.principal_left h'.principal_right, ←
    pairVal_eq_of_principal_eq hn h' hfu h'.principal_right]
  -- Weil reciprocity for `g` and `u`
  have hrec : eval (principal hF u) g = eval (principal hF g) u := by
    refine WeilReciprocity.eval_principal_comm hF ?_
    rw [h.principal_right, support_zsmul hn']
    exact hsupp.symm
  have hD' : D' = D + principal hF u := by rw [hu, add_sub_cancel]
  rw [pairVal, pairVal, eval_mul hfE (huE.zpow _), eval_zpow, hD', eval_add, hrec,
    h.principal_right, eval_zsmul]
  exact mul_div_mul_right_eq_div _ _ _

/-- **Moving the right divisor.** -/
theorem pairVal_eq_of_right (hn : n ≠ 0) {D E E' : TauCeti.Divisor k F} {f g g' : Fˣ}
    (h : Admissible hF n D E f g) (h' : Admissible hF n D E' f g')
    {u : Fˣ} (hu : principal hF u = E' - E) : pairVal D E' f g' = pairVal D E f g := by
  rw [pairVal_symm, pairVal_symm D E, pairVal_eq_of_left hn h.symm h'.symm hu]

/-- **Independence of the choices.** Two admissible data whose divisors have the same classes give
the same value. -/
theorem pairVal_eq (hn : n ≠ 0) {D E D' E' : TauCeti.Divisor k F} {f g f' g' : Fˣ}
    (h : Admissible hF n D E f g) (h' : Admissible hF n D' E' f' g')
    (hD : cls hF D h.degree_left = cls hF D' h'.degree_left)
    (hE : cls hF E h.degree_right = cls hF E' h'.degree_right) :
    pairVal D E f g = pairVal D' E' f' g' := by
  classical
  have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
  -- a representative of the class of `E` avoiding `D` and `D'`
  obtain ⟨E'', hE'', hcls, hdisj⟩ :=
    exists_cls_eq (cls hF E h.degree_right) (D.support ∪ D'.support)
  obtain ⟨u, hu⟩ := (cls_eq_cls_iff h.degree_right hE'').mp hcls.symm
  have hg'' : principal hF (g * u ^ (n : ℤ)) = (n : ℤ) • E'' := by
    rw [principal_mul, principal_zpow, h.principal_right, hu, ← smul_add, add_sub_cancel]
  have hdisj' := Finset.disjoint_union_left.mp hdisj.symm
  have h₁ : Admissible hF n D E'' f (g * u ^ (n : ℤ)) :=
    ⟨h.degree_left, hE'', h.principal_left, hg'', hdisj'.1⟩
  have h₂ : Admissible hF n D' E'' f' (g * u ^ (n : ℤ)) :=
    ⟨h'.degree_left, hE'', h'.principal_left, hg'', hdisj'.2⟩
  obtain ⟨v, hv⟩ := (cls_eq_cls_iff h.degree_left h'.degree_left).mp hD
  obtain ⟨w, hw⟩ := (cls_eq_cls_iff hE'' h'.degree_right).mp (hcls.trans hE)
  rw [← pairVal_eq_of_right hn h h₁ hu, ← pairVal_eq_of_left hn h₁ h₂ hv,
    pairVal_eq_of_right hn h₂ h' hw]

/-- The value is an `n`-th root of unity. Uses Weil reciprocity. -/
theorem pairVal_pow (hn : n ≠ 0) {D E : TauCeti.Divisor k F} {f g : Fˣ}
    (h : Admissible hF n D E f g) :
    pairVal D E f g ^ n = 1 := by
  have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hn
  have hrec : eval (principal hF f) g = eval (principal hF g) f := by
    refine WeilReciprocity.eval_principal_comm hF ?_
    rw [h.principal_left, h.principal_right, support_zsmul hn', support_zsmul hn']
    exact h.disjoint
  rw [← zpow_natCast, pairVal, div_zpow, ← eval_zsmul, ← eval_zsmul, ← h.principal_left,
    ← h.principal_right, hrec, div_self']

/-! ### Transport along semilinear automorphisms -/

section Transport

variable (σ : k ≃+* k) (τ : F ≃+* F) (hστ : ∀ c, τ (algebraMap k F c) = algebraMap k F (σ c))

omit [IsAlgClosed k] in
theorem disjoint_transport {D E : TauCeti.Divisor k F} (h : Disjoint D.support E.support) :
    Disjoint (transport σ τ hστ D).support (transport σ τ hστ E).support := by
  rw [Finset.disjoint_left] at h ⊢
  intro R hD hE
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff, coeff_transport] at hD hE
  exact h (TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff.2 hD) (TauCeti.AlgebraicGeometry.WeilDivisor.mem_support_iff.2 hE)

omit [IsAlgClosed k] in
/-- Transported admissible data are admissible. -/
theorem Admissible.transport {D E : TauCeti.Divisor k F} {f g : Fˣ}
    (h : Admissible hF n D E f g) :
    Admissible hF n (AbelKummer.transport σ τ hστ D) (AbelKummer.transport σ τ hστ E)
      (Units.map (τ : F →* F) f) (Units.map (τ : F →* F) g) :=
  ⟨by rw [degree_transport, h.degree_left], by rw [degree_transport, h.degree_right],
    by rw [← transport_principal σ τ hστ hF, h.principal_left, map_zsmul],
    by rw [← transport_principal σ τ hστ hF, h.principal_right, map_zsmul],
    disjoint_transport σ τ hστ h.disjoint⟩

/-- `(τ f)(τ E) / (τ g)(τ D) = σ (f(E) / g(D))`. -/
theorem pairVal_transport (hF : TauCeti.IsFunctionField k F) (D E : TauCeti.Divisor k F)
    (f g : Fˣ) :
    pairVal (transport σ τ hστ D) (transport σ τ hστ E) (Units.map (τ : F →* F) f)
        (Units.map (τ : F →* F) g) =
      Units.map (σ : k →* k) (pairVal D E f g) := by
  rw [pairVal, pairVal, eval_transport σ τ hστ (degree_place hF),
    eval_transport σ τ hστ (degree_place hF), map_div]

end Transport

/-! ### The pairing -/

variable (hF n) in
/-- Admissible data representing a pair of classes of `Pic⁰(F)`. -/
structure Datum (x y : Pic0 hF) where
  /-- The left divisor. -/
  D : TauCeti.Divisor k F
  /-- The right divisor. -/
  E : TauCeti.Divisor k F
  /-- A function with divisor `n • D`. -/
  f : Fˣ
  /-- A function with divisor `n • E`. -/
  g : Fˣ
  admissible : Admissible hF n D E f g
  cls_left : cls hF D admissible.degree_left = x
  cls_right : cls hF E admissible.degree_right = y

namespace Datum

variable {x y : Pic0 hF}

/-- The value `f(E) / g(D)` of a datum. -/
noncomputable def val (d : Datum hF n x y) : kˣ :=
  pairVal d.D d.E d.f d.g

theorem val_eq (hn : n ≠ 0) (d d' : Datum hF n x y) : d.val = d'.val :=
  pairVal_eq hn d.admissible d'.admissible (d.cls_left.trans d'.cls_left.symm)
    (d.cls_right.trans d'.cls_right.symm)

end Datum

omit [IsAlgClosed k] in
/-- Classes killed by `n` have admissible data. -/
theorem nonempty_datum {x y : Pic0 hF} (hx : n • x = 0) (hy : n • y = 0) :
    Nonempty (Datum hF n x y) := by
  obtain ⟨D, hD, rfl, -⟩ := exists_cls_eq x ∅
  obtain ⟨E, hE, rfl, hdisj⟩ := exists_cls_eq y D.support
  obtain ⟨f, hf⟩ := exists_principal_eq_nsmul hD hx
  obtain ⟨g, hg⟩ := exists_principal_eq_nsmul hE hy
  exact ⟨⟨D, E, f, g, ⟨hD, hE, hf, hg, hdisj.symm⟩, rfl, rfl⟩⟩

variable (hF n)

/-- The `n`-torsion `Pic⁰(F)[n]`. -/
noncomputable abbrev PicTorsion : AddSubgroup (Pic0 hF) :=
  AddSubgroup.torsionBy (Pic0 hF) (n : ℤ)

variable [NeZero (n : k)]

/-- A chosen datum for a pair of `n`-torsion classes. -/
noncomputable def datum (x y : PicTorsion hF n) : Datum hF n x y :=
  Classical.choice (nonempty_datum (AddSubgroup.torsionBy.nsmul_iff.mp x.2)
    (AddSubgroup.torsionBy.nsmul_iff.mp y.2))

/-- `e_n(x, y)` as a unit of `k`. -/
noncomputable def weilPairingUnit (x y : PicTorsion hF n) : kˣ :=
  (datum hF n x y).val

variable {hF n}

/-- `e_n(x, y)` is the value of any datum for `x, y`. -/
theorem weilPairingUnit_eq {x y : PicTorsion hF n} (d : Datum hF n x y) :
    weilPairingUnit hF n x y = d.val :=
  Datum.val_eq (NeZero.of_neZero_natCast k).out _ _

theorem weilPairingUnit_mem (x y : PicTorsion hF n) :
    weilPairingUnit hF n x y ∈ rootsOfUnity n k :=
  (mem_rootsOfUnity _ _).mpr
    (pairVal_pow (NeZero.of_neZero_natCast k).out (datum hF n x y).admissible)

theorem weilPairingUnit_add_left (x₁ x₂ y : PicTorsion hF n) :
    weilPairingUnit hF n (x₁ + x₂) y = weilPairingUnit hF n x₁ y * weilPairingUnit hF n x₂ y := by
  classical
  have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.of_neZero_natCast k).out
  obtain ⟨D₁, hD₁, h₁, -⟩ := exists_cls_eq (x₁ : Pic0 hF) ∅
  obtain ⟨D₂, hD₂, h₂, -⟩ := exists_cls_eq (x₂ : Pic0 hF) ∅
  obtain ⟨E, hE, hy, hdisj⟩ := exists_cls_eq (y : Pic0 hF) (D₁.support ∪ D₂.support)
  obtain ⟨f₁, hf₁⟩ := exists_principal_eq_nsmul hD₁
    (h₁ ▸ AddSubgroup.torsionBy.nsmul_iff.mp x₁.2)
  obtain ⟨f₂, hf₂⟩ := exists_principal_eq_nsmul hD₂
    (h₂ ▸ AddSubgroup.torsionBy.nsmul_iff.mp x₂.2)
  obtain ⟨g, hg⟩ := exists_principal_eq_nsmul hE (hy ▸ AddSubgroup.torsionBy.nsmul_iff.mp y.2)
  have hd := Finset.disjoint_union_right.mp hdisj
  have hsum : Disjoint (D₁ + D₂).support E.support :=
    Finset.disjoint_of_subset_left Finsupp.support_add
      (Finset.disjoint_union_left.mpr ⟨hd.1.symm, hd.2.symm⟩)
  have hD : degree (D₁ + D₂) = 0 := by rw [degree_add, hD₁, hD₂, add_zero]
  rw [weilPairingUnit_eq ⟨D₁ + D₂, E, f₁ * f₂, g,
      ⟨hD, hE, by rw [principal_mul, hf₁, hf₂, smul_add], hg, hsum⟩,
      by rw [cls_add hD₁ hD₂, h₁, h₂]; rfl, hy⟩,
    weilPairingUnit_eq ⟨D₁, E, f₁, g, ⟨hD₁, hE, hf₁, hg, hd.1.symm⟩, h₁, hy⟩,
    weilPairingUnit_eq ⟨D₂, E, f₂, g, ⟨hD₂, hE, hf₂, hg, hd.2.symm⟩, h₂, hy⟩]
  simp only [Datum.val, pairVal]
  rw [eval_mul (isUnitAtSupport_of_disjoint hn' hf₁ hd.1)
    (isUnitAtSupport_of_disjoint hn' hf₂ hd.2), eval_add]
  exact mul_div_mul_comm _ _ _ _

theorem weilPairingUnit_add_right (x y₁ y₂ : PicTorsion hF n) :
    weilPairingUnit hF n x (y₁ + y₂) = weilPairingUnit hF n x y₁ * weilPairingUnit hF n x y₂ := by
  classical
  have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.of_neZero_natCast k).out
  obtain ⟨D, hD, hx, -⟩ := exists_cls_eq (x : Pic0 hF) ∅
  obtain ⟨E₁, hE₁, h₁, hd₁⟩ := exists_cls_eq (y₁ : Pic0 hF) D.support
  obtain ⟨E₂, hE₂, h₂, hd₂⟩ := exists_cls_eq (y₂ : Pic0 hF) D.support
  obtain ⟨f, hf⟩ := exists_principal_eq_nsmul hD (hx ▸ AddSubgroup.torsionBy.nsmul_iff.mp x.2)
  obtain ⟨g₁, hg₁⟩ := exists_principal_eq_nsmul hE₁
    (h₁ ▸ AddSubgroup.torsionBy.nsmul_iff.mp y₁.2)
  obtain ⟨g₂, hg₂⟩ := exists_principal_eq_nsmul hE₂
    (h₂ ▸ AddSubgroup.torsionBy.nsmul_iff.mp y₂.2)
  have hsum : Disjoint D.support (E₁ + E₂).support :=
    Finset.disjoint_of_subset_right Finsupp.support_add
      (Finset.disjoint_union_right.mpr ⟨hd₁.symm, hd₂.symm⟩)
  have hE : degree (E₁ + E₂) = 0 := by rw [degree_add, hE₁, hE₂, add_zero]
  rw [weilPairingUnit_eq ⟨D, E₁ + E₂, f, g₁ * g₂,
      ⟨hD, hE, hf, by rw [principal_mul, hg₁, hg₂, smul_add], hsum⟩,
      hx, by rw [cls_add hE₁ hE₂, h₁, h₂]; rfl⟩,
    weilPairingUnit_eq ⟨D, E₁, f, g₁, ⟨hD, hE₁, hf, hg₁, hd₁.symm⟩, hx, h₁⟩,
    weilPairingUnit_eq ⟨D, E₂, f, g₂, ⟨hD, hE₂, hf, hg₂, hd₂.symm⟩, hx, h₂⟩]
  simp only [Datum.val, pairVal]
  rw [eval_mul (isUnitAtSupport_of_disjoint hn' hg₁ hd₁.symm)
    (isUnitAtSupport_of_disjoint hn' hg₂ hd₂.symm), eval_add]
  exact mul_div_mul_comm _ _ _ _

variable (hF n)

/-- **The Weil pairing** `e_n : Pic⁰(F)[n] × Pic⁰(F)[n] → μ_n(k)`, `e_n(x, y) = f(E) / g(D)` for
admissible data (`weilPairing_eq`). -/
noncomputable def weilPairing :
    PicTorsion hF n →+ PicTorsion hF n →+ Additive (rootsOfUnity n k) :=
  AddMonoidHom.mk'
    (fun x ↦ AddMonoidHom.mk'
      (fun y ↦ Additive.ofMul ⟨weilPairingUnit hF n x y, weilPairingUnit_mem x y⟩)
      fun y₁ y₂ ↦ Additive.toMul.injective (Subtype.ext (weilPairingUnit_add_right x y₁ y₂)))
    fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦
      Additive.toMul.injective (Subtype.ext (weilPairingUnit_add_left x₁ x₂ y))

variable {hF n}

/-- **The Weil pairing on admissible data**: `e_n(x, y) = f(E) / g(D)` whenever `D, E` represent
`x, y`, have disjoint supports, and `div f = n • D`, `div g = n • E`. -/
theorem weilPairing_eq {D E : TauCeti.Divisor k F} {f g : Fˣ} (h : Admissible hF n D E f g)
    {x y : PicTorsion hF n} (hx : cls hF D h.degree_left = x)
    (hy : cls hF E h.degree_right = y) :
    ((Additive.toMul (weilPairing hF n x y) : rootsOfUnity n k) : kˣ) = eval E f / eval D g :=
  weilPairingUnit_eq ⟨D, E, f, g, h, hx, hy⟩

/-- **Compatibility in `n`**: `e_{mn}(x, y) = e_n(m • x, y)` for `x ∈ Pic⁰[mn]` and
`y ∈ Pic⁰[n]`. -/
theorem weilPairing_mul_left (m : ℕ) [NeZero ((m * n : ℕ) : k)] (x : PicTorsion hF (m * n))
    (y : PicTorsion hF n) :
    ((Additive.toMul (weilPairing hF (m * n) x ⟨y, AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [mul_smul, AddSubgroup.torsionBy.nsmul_iff.mp y.2, smul_zero])⟩) :
        rootsOfUnity (m * n) k) : kˣ) =
      ((Additive.toMul (weilPairing hF n ⟨m • (x : Pic0 hF), AddSubgroup.torsionBy.nsmul_iff.mpr
        (by rw [← mul_smul, mul_comm n m]; exact AddSubgroup.torsionBy.nsmul_iff.mp x.2)⟩ y) :
          rootsOfUnity n k) : kˣ) := by
  classical
  have hm : m ≠ 0 := left_ne_zero_of_mul (NeZero.of_neZero_natCast k (n := m * n)).out
  have hm' : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
  obtain ⟨D, hD, hx, -⟩ := exists_cls_eq (x : Pic0 hF) ∅
  obtain ⟨E, hE, hy, hdisj⟩ := exists_cls_eq (y : Pic0 hF) D.support
  obtain ⟨f, hf⟩ := exists_principal_eq_nsmul hD (hx ▸ AddSubgroup.torsionBy.nsmul_iff.mp x.2)
  obtain ⟨g, hg⟩ := exists_principal_eq_nsmul hE (hy ▸ AddSubgroup.torsionBy.nsmul_iff.mp y.2)
  have hmD : degree ((m : ℤ) • D) = 0 := by rw [degree_zsmul, hD, mul_zero]
  rw [weilPairing_eq (D := D) (E := E) (f := f) (g := g ^ (m : ℤ))
      ⟨hD, hE, hf, by rw [principal_zpow, hg, smul_smul, Nat.cast_mul], hdisj.symm⟩ hx hy,
    weilPairing_eq (D := (m : ℤ) • D) (E := E) (f := f) (g := g)
      ⟨hmD, hE, by rw [hf, smul_smul, Nat.cast_mul, mul_comm], hg,
        by rw [support_zsmul hm']; exact hdisj.symm⟩
      (by rw [cls_zsmul _ hD, hx, natCast_zsmul]) hy,
    eval_zpow, eval_zsmul]

/-- **Standard result.** The Weil pairing is alternating: `e_n(x, x) = 1`. By E. W. Howe, *The Weil
pairing and the Hilbert symbol*, Math. Ann. 305 (1996), 387–392, Theorem 1, the formula
`f(E) / g(D)` is the Weil pairing of `J[n]` for the principal polarization of the Jacobian `J` of
the curve (`Pic⁰(F) = J(k)`), and that pairing is alternating: J. S. Milne, *Abelian Varieties*
(course notes, 2008), §13, Weil pairings.

A Lean proof exists only for elliptic curves (TauCeti,
`AlgebraicGeometry/EllipticCurve/Isogeny/MulByInt/WeilPairing/Basic.lean`, `weilPairing_self`);
Mathlib and openai/math have no Weil pairing. -/
theorem weilPairing_self (x : PicTorsion hF n) : weilPairing hF n x x = 0 := by
  have hn' : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.of_neZero_natCast k).out
  obtain ⟨D, hD, hx, -⟩ := exists_cls_eq (x : Pic0 hF) ∅
  obtain ⟨E, hE, hx', hdisj⟩ := exists_cls_eq (x : Pic0 hF) D.support
  obtain ⟨f, hf⟩ := exists_principal_eq_nsmul hD (hx ▸ AddSubgroup.torsionBy.nsmul_iff.mp x.2)
  obtain ⟨h, hh⟩ := (cls_eq_cls_iff hD hE).mp (hx.trans hx'.symm)
  have hg : principal hF (f * h ^ (n : ℤ)) = (n : ℤ) • E := by
    rw [principal_mul, principal_zpow, hf, hh, ← smul_add, add_sub_cancel]
  have key := weilPairing_eq (⟨hD, hE, hf, hg, hdisj.symm⟩ : Admissible hF n D E f _) hx hx'
  rw [eval_eq_eval_mul_zpow hF hn' hD hdisj.symm hf hh, div_self'] at key
  exact Additive.toMul.injective (Subtype.ext key)

/-- The Weil pairing is skew-symmetric. -/
theorem weilPairing_add_swap (x y : PicTorsion hF n) :
    weilPairing hF n x y + weilPairing hF n y x = 0 := by
  have h := weilPairing_self (x + y)
  simp only [map_add, AddMonoidHom.add_apply, weilPairing_self, zero_add, add_zero] at h
  rwa [add_comm] at h

theorem weilPairing_eq_zero_iff {x y : PicTorsion hF n} :
    weilPairing hF n x y = 0 ↔ weilPairingUnit hF n x y = 1 :=
  ⟨fun h ↦ congrArg (fun z ↦ ((Additive.toMul z : rootsOfUnity n k) : kˣ)) h,
    fun h ↦ Additive.toMul.injective (Subtype.ext h)⟩

theorem weilPairing_eq_zero_iff_comm {x y : PicTorsion hF n} :
    weilPairing hF n x y = 0 ↔ weilPairing hF n y x = 0 := by
  rw [eq_neg_of_add_eq_zero_left (weilPairing_add_swap x y), neg_eq_zero]

/-- For `N = m ℓ`, `x ∈ Pic⁰[ℓ]` and `z ∈ Pic⁰[N]`: `e_N(x, z) = 1` iff `e_ℓ(x, m • z) = 1`. -/
theorem weilPairing_eq_zero_iff_of_mul {N m ℓ : ℕ} (hN : N = m * ℓ) [NeZero (N : k)]
    [NeZero (ℓ : k)] {x z : PicTorsion hF N} {x' y' : PicTorsion hF ℓ}
    (hx : (x : Pic0 hF) = x') (hz : m • (z : Pic0 hF) = y') :
    weilPairing hF N x z = 0 ↔ weilPairing hF ℓ x' y' = 0 := by
  subst hN
  obtain ⟨x', hx'm⟩ := x'
  obtain ⟨y', hy'm⟩ := y'
  simp only at hx hz
  subst hx hz
  have key := weilPairing_mul_left m z ⟨x, hx'm⟩
  rw [weilPairing_eq_zero_iff_comm, weilPairing_eq_zero_iff_comm (n := ℓ), weilPairing_eq_zero_iff,
    weilPairing_eq_zero_iff]
  exact iff_of_eq (congrArg (· = 1) key)

/-- **Standard result.** The Weil pairing `e_ℓ` is nondegenerate for a prime `ℓ ≠ char k`: a
class pairing trivially with all of `Pic⁰(F)[ℓ]` is zero. By E. W. Howe, *The Weil pairing and
the Hilbert symbol*, Math. Ann. 305 (1996), 387–392, Theorem 1, `e_ℓ` is the Weil pairing
`e_ℓ^λ` of `J[ℓ]` for the principal polarization `λ` of the Jacobian `J` (`Pic⁰(F) = J(k)`).
That pairing is nondegenerate: J. S. Milne, *Abelian Varieties* (v2.00, 2008), §13, after
D. Mumford, *Abelian Varieties*, §20, p. 184, and J. S. Milne, *Abelian Varieties* (in
*Arithmetic Geometry*, Springer, 1986), §16.

The proof here uses the divisor formula directly. If `div f = nD` and the class of `D` is
nonzero, then `f` is not an nth power. On the cover obtained by adjoining an nth root of `f`,
divide a difference of two conjugate places by `n` in `Pic⁰` and push down to get a test class
(`Cover.exists_test_divisor`). -/
theorem weilPairing_nondegenerate_prime (hn : n.Prime) (x : PicTorsion hF n)
    (h : ∀ y, weilPairing hF n x y = 0) : x = 0 := by
  by_contra hx
  obtain ⟨D, hD, hDx, _⟩ := exists_cls_eq (x : Pic0 hF) ∅
  have hnD : n • cls hF D hD = 0 := by
    rw [hDx]
    exact AddSubgroup.torsionBy.nsmul_iff.mp x.2
  obtain ⟨f, hf⟩ := exists_principal_eq_nsmul hD hnD
  have hne (a : F) : a ^ n ≠ (f : F) := by
    intro ha
    have hz : cls hF D hD = 0 := (degreeZeroClassHom_eq_zero_iff hF).mpr
      (Cover.principal_of_pow hF hn.pos D f hf a ha)
    exact hx (Subtype.ext (hDx.symm.trans hz))
  obtain ⟨E, g, hE, hg, hd, he⟩ := Cover.exists_test_divisor hF hn D f hf hne
  have hnE : n • cls hF E hE = 0 := by
    rw [← natCast_zsmul, ← cls_zsmul]
    exact (degreeZeroClassHom_eq_zero_iff hF).mpr ⟨g, hg⟩
  let y : PicTorsion hF n := ⟨cls hF E hE, AddSubgroup.torsionBy.nsmul_iff.mpr hnE⟩
  have hp : Admissible hF n D E f g := ⟨hD, hE, hf, hg, hd⟩
  exact he ((weilPairing_eq hp (x := x) (y := y) hDx rfl).symm.trans
    ((weilPairing_eq_zero_iff).mp (h y)))

/-- **Standard result.** The Weil pairing is nondegenerate when `n ≠ 0` in `k`: a class pairing
trivially with all of `Pic⁰(F)[n]` is zero. Same references as `weilPairing_self`: by Howe's
Theorem 1, `e_n` is the Weil pairing of `J[n]` for the principal polarization, which is perfect
(Milne, *Abelian Varieties*, course notes, 2008, §13).

Proved from the prime case `weilPairing_nondegenerate_prime` and the divisibility of `Pic⁰(F)`
(`exists_nsmul_eq`): if `x ≠ 0`, a multiple `x'` of `x` has prime order `ℓ`, and for `n = m ℓ`
and `y' = m • z`, `e_ℓ(x', y') = e_n(x', z)` by `weilPairing_mul_left` and skew-symmetry. -/
theorem weilPairing_nondegenerate (x : PicTorsion hF n) (h : ∀ y, weilPairing hF n x y = 0) :
    x = 0 := by
  by_contra hx
  have hn0 : n ≠ 0 := (NeZero.of_neZero_natCast k).out
  have hx0 : (x : Pic0 hF) ≠ 0 := fun h0 ↦ hx (Subtype.ext h0)
  set d := addOrderOf (x : Pic0 hF) with hd
  have hdn : d ∣ n := addOrderOf_dvd_of_nsmul_eq_zero (AddSubgroup.torsionBy.nsmul_iff.mp x.2)
  have hd0 : d ≠ 0 := fun h0 ↦ hn0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hdn))
  have hd1 : d ≠ 1 := fun h1 ↦ hx0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  set ℓ := d.minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime hd1
  obtain ⟨c, hc⟩ := Nat.minFac_dvd d
  obtain ⟨m, hm⟩ := (Nat.minFac_dvd d).trans hdn
  rw [mul_comm] at hm
  have hm0 : m ≠ 0 := by rintro rfl; exact hn0 (by rw [hm, zero_mul])
  -- `x' = c • x` has order `ℓ`
  set x' : Pic0 hF := c • (x : Pic0 hF)
  have hx'ℓ : ℓ • x' = 0 := by rw [smul_smul, ← hc]; exact addOrderOf_nsmul_eq_zero _
  have hx'0 : x' ≠ 0 := by
    intro h0
    have hcpos : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; exact hd0 (by rw [hc, mul_zero]))
    have := addOrderOf_le_of_nsmul_eq_zero hcpos h0
    have hℓ2 := hℓ.two_le
    rw [← hd, hc] at this
    nlinarith
  have : NeZero (ℓ : k) :=
    ⟨fun h0 ↦ (NeZero.ne (n : k)) (by rw [hm, Nat.cast_mul, h0, mul_zero])⟩
  have hx'mem : x' ∈ PicTorsion hF ℓ := AddSubgroup.torsionBy.nsmul_iff.mpr hx'ℓ
  refine hx'0 (congrArg Subtype.val (weilPairing_nondegenerate_prime hℓ ⟨x', hx'mem⟩ ?_))
  intro y'
  obtain ⟨z, hz⟩ := exists_nsmul_eq hF hm0 (y' : Pic0 hF)
  have hzmem : z ∈ PicTorsion hF n := AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [hm, mul_comm, mul_smul, hz, AddSubgroup.torsionBy.nsmul_iff.mp y'.2])
  have hx'n : x' ∈ PicTorsion hF n := AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [hm, mul_smul, hx'ℓ, smul_zero])
  refine (weilPairing_eq_zero_iff_of_mul hm (x := ⟨x', hx'n⟩) (z := ⟨z, hzmem⟩) rfl hz).mp ?_
  have hcx : (⟨x', hx'n⟩ : PicTorsion hF n) = c • x := rfl
  rw [hcx, map_nsmul, AddMonoidHom.smul_apply, h, smul_zero]

/-- **Galois equivariance**: for a semilinear automorphism `(σ, τ)` of `k ⊆ F`,
`e_n(τ x, τ y) = σ (e_n(x, y))`, where `τ x` is represented by the transported divisor. -/
theorem weilPairing_transport (σ : k ≃+* k) (τ : F ≃+* F)
    (hστ : ∀ c, τ (algebraMap k F c) = algebraMap k F (σ c)) {D E : TauCeti.Divisor k F}
    {f g : Fˣ} (h : Admissible hF n D E f g) {x y x' y' : PicTorsion hF n}
    (hx : cls hF D h.degree_left = x) (hy : cls hF E h.degree_right = y)
    (hx' : cls hF (transport σ τ hστ D) (h.transport σ τ hστ).degree_left = x')
    (hy' : cls hF (transport σ τ hστ E) (h.transport σ τ hστ).degree_right = y') :
    ((Additive.toMul (weilPairing hF n x' y') : rootsOfUnity n k) : kˣ) =
      Units.map (σ : k →* k) (Additive.toMul (weilPairing hF n x y) : rootsOfUnity n k) := by
  rw [weilPairing_eq (h.transport σ τ hστ) hx' hy', weilPairing_eq h hx hy]
  exact pairVal_transport σ τ hστ hF D E f g

end SectionConjecture.WeilPairing
