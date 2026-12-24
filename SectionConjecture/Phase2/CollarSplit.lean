import SectionConjecture.Phase2.CollarTransfer
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Splitting the overlap algebras

In §3 of *The p-adic section conjecture*, the ramified factors over a
branch disk have equations X^e = t. On the pullback of a closed annulus,
the geometric estimates give a single root of t of order divisible by
all the e. This splits every factor, including over a disconnected annulus.
-/

open Polynomial
open scoped BigOperators

namespace SectionConjecture.Phase2

variable {Ω R : Type*} [Field Ω] [CommRing R] [Algebra Ω R]

/-- The linear root indexed by a root of unity on the overlap in
`prop:patching` of *The p-adic section conjecture*. -/
def collarRoot (q : Rˣ) (e m : ℕ) (ζ : rootsOfUnity e Ω) : R :=
  algebraMap Ω R (((ζ : Ωˣ) : Ω)) * ((q : R) ^ (m / e))

/-- The overlap polynomial from `prop:patching` factors after adjoining the collar root.
Specialization from a polynomial coefficient ring gives the identity over any algebra `R`. -/
theorem collarPolynomial_eq_prod [IsAlgClosed Ω] [CharZero Ω] (q : Rˣ) {e m : ℕ}
    [Fintype (rootsOfUnity e Ω)] (he : 0 < e) (hm : e ∣ m) :
    (X : R[X]) ^ e - C ((q : R) ^ m) =
      ∏ ζ : rootsOfUnity e Ω, (X - C (collarRoot q e m ζ)) := by
  let : NeZero e := ⟨he.ne'⟩
  let : NeZero (e : Ω) := ⟨Nat.cast_ne_zero.mpr he.ne'⟩
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω e
  let r : R := (q : R) ^ (m / e)
  have hr : r ^ e = (q : R) ^ m := by
    rw [← pow_mul, Nat.div_mul_cancel hm]
  have hpoly :
      (X : Polynomial (Polynomial Ω)) ^ e - C ((X : Polynomial Ω) ^ e) =
        ∏ i ∈ Finset.range e, (X - C ((C μ : Polynomial Ω) ^ i * X)) :=
    X_pow_sub_C_eq_prod (hμ.map_of_injective C_injective) he rfl
  let f : Polynomial Ω →+* R := (aeval r).toRingHom
  have hfX : f X = r := aeval_X r
  have hfC (a : Ω) : f (C a) = algebraMap Ω R a := aeval_C r a
  have hR :
      (X : R[X]) ^ e - C (r ^ e) =
        ∏ i ∈ Finset.range e, (X - C ((algebraMap Ω R μ) ^ i * r)) := by
    simpa only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, Polynomial.map_prod,
      map_pow, map_mul, hfX, hfC] using congrArg (Polynomial.map f) hpoly
  let b (i : Fin e) := hμ.toRootsOfUnity ^ (i : ℕ)
  have hb (i : Fin e) : (((b i : rootsOfUnity e Ω) : Ωˣ) : Ω) = μ ^ (i : ℕ) := by
    simp only [b, rootsOfUnity.coe_pow, hμ.val_toRootsOfUnity_coe]
  have hbij : Function.Bijective b := by
    constructor
    · intro i j hij
      apply Fin.ext
      apply hμ.pow_inj i.isLt j.isLt
      exact (hb i).symm.trans ((congrArg (fun ζ : rootsOfUnity e Ω ↦ ζ.val.val) hij).trans (hb j))
    · intro ζ
      obtain ⟨i, hi, hζ⟩ := hμ.eq_pow_of_pow_eq_one
        ((mem_rootsOfUnity' e (ζ : Ωˣ)).mp ζ.property)
      exact ⟨⟨i, hi⟩, rootsOfUnity.coe_injective ((hb ⟨i, hi⟩).trans hζ)⟩
  rw [← hr, hR, ← Fin.prod_univ_eq_prod_range]
  refine Fintype.prod_equiv (Equiv.ofBijective b hbij) _ _ fun i ↦ ?_
  simp only [Equiv.ofBijective_apply, collarRoot, hb, map_pow, r]

/-- Distinct linear roots on the collar have unit difference. Thus the associated linear
factors in `prop:patching` of *The p-adic section conjecture* are comaximal. -/
theorem collarRoot_sub_isUnit (q : Rˣ) (e m : ℕ) :
    Pairwise fun ζ η : rootsOfUnity e Ω ↦ IsUnit (collarRoot q e m ζ - collarRoot q e m η) := by
  intro ζ η hne
  have hd : ζ.val.val - η.val.val ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hne (rootsOfUnity.coe_injective h)
  rw [collarRoot, collarRoot, ← sub_mul, ← map_sub]
  exact ((isUnit_iff_ne_zero.mpr hd).map (algebraMap Ω R)).mul (q.isUnit.pow _)

end SectionConjecture.Phase2

namespace SectionConjecture.Phase2

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- The algebraic splitting on a collar in `prop:patching` of *The p-adic section
conjecture*. A product of linear factors with invertible pairwise root differences
defines the product of copies of the coefficient ring. -/
noncomputable def adjoinRootProdXSubCEquiv (a : ι → R)
    (ha : Pairwise fun i j => IsUnit (a i - a j)) :
    AdjoinRoot (∏ i, (X - C (a i))) ≃ₐ[R] (ι → R) := by
  classical
  let I (i : ι) : Ideal R[X] := Ideal.span {X - C (a i)}
  have hI : Pairwise fun i j => IsCoprime (I i) (I j) := by
    intro i j hij
    exact (Ideal.isCoprime_span_singleton_iff _ _).mpr
      (isCoprime_X_sub_C_of_isUnit_sub (ha hij))
  have hprod : Ideal.span {∏ i, (X - C (a i))} = ⨅ i, I i := by
    calc
      Ideal.span {∏ i, (X - C (a i))} = ∏ i, I i := (Ideal.prod_span_singleton _ _).symm
      _ = ⨅ i, I i := by
        simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := I)
          (by
            intro i _ j _ hij
            exact hI hij)
  let e : (R[X] ⧸ ⨅ i, I i) ≃ₐ[R] (∀ i, R[X] ⧸ I i) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient I hI) (fun _ => rfl)
  exact (Ideal.quotientEquivAlgOfEq R hprod).trans
    (e.trans (AlgEquiv.piCongrRight fun i => quotientSpanXSubCAlgEquiv (a i)))

/-- The collar splitting is simultaneous polynomial evaluation at the roots. -/
@[simp] theorem adjoinRootProdXSubCEquiv_mk (a : ι → R)
    (ha : Pairwise fun i j => IsUnit (a i - a j)) (p : R[X]) (i : ι) :
    adjoinRootProdXSubCEquiv a ha (AdjoinRoot.mk (∏ j, (X - C (a j))) p) i =
      p.eval (a i) :=
  rfl

/-- The distinguished root maps to the tuple of roots in the collar splitting. -/
@[simp] theorem adjoinRootProdXSubCEquiv_root (a : ι → R)
    (ha : Pairwise fun i j => IsUnit (a i - a j)) :
    adjoinRootProdXSubCEquiv a ha (AdjoinRoot.root (∏ j, (X - C (a j)))) = a := by
  funext i
  rw [← AdjoinRoot.mk_X, adjoinRootProdXSubCEquiv_mk, eval_X]

end SectionConjecture.Phase2

namespace SectionConjecture.Phase2

variable {Ω R : Type*} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] [CommRing R] [Algebra Ω R]

/-- A collar factor of ramification index `e` in `prop:patching` of *The p-adic
section conjecture* splits into sheets indexed by the `e`-th roots of unity. -/
noncomputable def collarSplit (q t : Rˣ) {e m : ℕ} (he : 0 < e) (hm : e ∣ m)
    (hq : (q : R) ^ m = (t : R)) :
    AdjoinRoot ((X : R[X]) ^ e - C (t : R)) ≃ₐ[R] (rootsOfUnity e Ω → R) := by
  let : NeZero e := ⟨he.ne'⟩
  let : Fintype (rootsOfUnity e Ω) := Fintype.ofFinite _
  have hpoly : (X : R[X]) ^ e - C (t : R) =
      ∏ ζ : rootsOfUnity e Ω, (X - C (collarRoot q e m ζ)) := by
    rw [← hq]
    exact collarPolynomial_eq_prod (Ω := Ω) q he hm
  exact (AdjoinRoot.algEquivOfEq R _ _ hpoly).trans
    (adjoinRootProdXSubCEquiv (collarRoot q e m) (collarRoot_sub_isUnit q e m))

/-- The distinguished root on each collar sheet is the chosen power of `q`
multiplied by the root of unity indexing that sheet. -/
@[simp] theorem collarSplit_root (q t : Rˣ) {e m : ℕ} (he : 0 < e) (hm : e ∣ m)
    (hq : (q : R) ^ m = (t : R)) :
    collarSplit q t he hm hq (AdjoinRoot.root ((X : R[X]) ^ e - C (t : R))) =
      (collarRoot q e m : rootsOfUnity e Ω → R) := by
  simp only [collarSplit, AlgEquiv.trans_apply, AdjoinRoot.algEquivOfEq_root,
    adjoinRootProdXSubCEquiv_root]

/-- Taking the product over the local factors above one branch point gives the
overlap algebra of `prop:patching`. Each sheet is indexed by a local factor
and a root of unity of the corresponding order. -/
noncomputable def collarSplitProduct {ι : Type*} (q t : Rˣ) (e : ι → ℕ) {m : ℕ}
    (he : ∀ i, 0 < e i) (hm : ∀ i, e i ∣ m) (hq : (q : R) ^ m = (t : R)) :
    (∀ i, AdjoinRoot ((X : R[X]) ^ e i - C (t : R))) ≃ₐ[R]
      ((Σ i, rootsOfUnity (e i) Ω) → R) :=
  (AlgEquiv.piCongrRight fun i => collarSplit q t (he i) (hm i) hq).trans
    { (Equiv.piCurry (fun (i : ι) (_ : rootsOfUnity (e i) Ω) => R)).symm with
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

/-- The product splitting acts separately on each local factor. -/
@[simp] theorem collarSplitProduct_apply {ι : Type*} (q t : Rˣ) (e : ι → ℕ) {m : ℕ}
    (he : ∀ i, 0 < e i) (hm : ∀ i, e i ∣ m) (hq : (q : R) ^ m = (t : R))
    (x : ∀ i, AdjoinRoot ((X : R[X]) ^ e i - C (t : R))) (i : ι)
    (ζ : rootsOfUnity (e i) Ω) :
    collarSplitProduct q t e he hm hq x ⟨i, ζ⟩ =
      collarSplit q t (he i) (hm i) hq (x i) ζ :=
  rfl

end SectionConjecture.Phase2


namespace SectionConjecture.Phase2

open Filter
open scoped Topology

/-- Geometrically convergent approximations to a root on a collar yield an
actual unit root in the complete normed ring. This is the convergence step
for `HasCollarRoot` in §5 of the p-adic section conjecture preprint. -/
theorem exists_unit_root_of_geometric_approximation {A : Type*}
    [NormedCommRing A] [CompleteSpace A] (t : Aˣ) {m : ℕ} (hm : 0 < m)
    (q : ℕ → A) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1)
    (hpow : ∀ n : ℕ, ‖q n ^ m - (t : A)‖ ≤ ρ ^ n)
    (hdiff : ∀ n : ℕ, ‖q (n + 1) - q n‖ ≤ ρ ^ n) :
    ∃ u : Aˣ, (u : A) ^ m = (t : A) ∧ Tendsto q atTop (𝓝 (u : A)) := by
  have hc : CauchySeq q := cauchySeq_of_le_geometric ρ 1 hρ fun n ↦ by
    rw [dist_comm, dist_eq_norm, one_mul]
    exact hdiff n
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have ht : Tendsto (fun n ↦ q n ^ m) atTop (𝓝 (t : A)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_eq_norm]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hpow
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ)
  have he : a ^ m = (t : A) := tendsto_nhds_unique (ha.pow m) ht
  obtain ⟨u, hu⟩ := (isUnit_pow_iff hm.ne').mp (he.symm ▸ t.isUnit)
  exact ⟨u, hu.symm ▸ he, hu.symm ▸ ha⟩

end SectionConjecture.Phase2


namespace SectionConjecture.Phase2

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- The subring of the auxiliary function field regular over the punctured
line. These functions restrict to every closed collar of the parameter. -/
def collarRing (D : IntermediateField K₀ (Ω F)) (t : K₀) : Subring (Ω F) where
  carrier := {x | x ∈ D ∧ ∀ (P : Place k F) (V : ValuationSubring (Ω F)),
    LiesOver k F V P → V.valuation (t : Ω F) = 1 → x ∈ V}
  zero_mem' := ⟨D.zero_mem, fun _ V _ _ ↦ V.zero_mem⟩
  one_mem' := ⟨D.one_mem, fun _ V _ _ ↦ V.one_mem⟩
  add_mem' hx hy := ⟨D.add_mem hx.1 hy.1, fun P V h h' ↦
    V.add_mem _ _ (hx.2 P V h h') (hy.2 P V h h')⟩
  neg_mem' hx := ⟨D.neg_mem hx.1, fun P V h h' ↦ V.neg_mem _ (hx.2 P V h h')⟩
  mul_mem' hx hy := ⟨D.mul_mem hx.1 hy.1, fun P V h h' ↦
    V.mul_mem _ _ (hx.2 P V h h') (hy.2 P V h h')⟩

/-- The coordinate is a unit away from its zeros and poles. -/
noncomputable def collarUnit (D : IntermediateField K₀ (Ω F)) (t : K₀) (ht : t ≠ 0) :
    (collarRing D t)ˣ where
  val := ⟨t, D.algebraMap_mem t, fun _ V _ h ↦ (V.valuation_le_one_iff _).mp h.le⟩
  inv := ⟨(t : Ω F)⁻¹, D.inv_mem (D.algebraMap_mem t), fun _ V _ h ↦
    (V.valuation_le_one_iff _).mp (by rw [map_inv₀, h, inv_one])⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ (show (t : Ω F) ≠ 0 from fun e ↦ ht (Subtype.ext e)))
  inv_val := Subtype.ext (inv_mul_cancel₀ (show (t : Ω F) ≠ 0 from fun e ↦ ht (Subtype.ext e)))

/-- Splitting on a collar with the given ramification profile (§3,
`lem:local-normal-form`). A complete normed algebra can be used to
evaluate the regular functions provided its norm is bounded by the
valuation estimates on the closed annulus. -/
def SplitsOnCollar (p : ℕ) (W : ValuationSubring (Ω F)) (D : IntermediateField K₀ (Ω F))
    (t : K₀) (N : ℕ) {s : ℕ} (e : Fin s → ℕ) : Prop :=
  ∃ ht : t ≠ 0,
    ∃ a b : ℕ, N ≤ a ∧ a < b ∧
      ∀ (C A : Type) [Field C] [CharZero C] [IsAlgClosed C]
        [NormedCommRing A] [CompleteSpace A] [Algebra C A] (f : collarRing D t →+* A),
        (∀ (x : collarRing D t) (n : ℕ),
          (∀ V : ValuationSubring (Ω F), IsCoatom V →
            (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
            V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) →
            V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ a →
            V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ n) →
          ‖f x‖ ≤ (1 / (p : ℝ)) ^ n) →
        Nonempty ((∀ i, AdjoinRoot ((X : A[X]) ^ e i -
            Polynomial.C (f (collarUnit D t ht : collarRing D t)))) ≃ₐ[A]
              ((Σ i, rootsOfUnity (e i) C) → A))

/-- The uniform estimates give a unit root on the closed collar before choosing
the local ramification indices in §3, `prop:patching`. The same root can also be
rescaled when the estimated parameter is a power of the local coordinate. -/
theorem HasCollarRoot.exists_unit_on_collar {p m N : ℕ} [Fact p.Prime]
    {W : ValuationSubring (Ω F)} {D : IntermediateField K₀ (Ω F)} {t : K₀}
    (h : HasCollarRoot p W D t m N) (ht : t ≠ 0) (hm : 0 < m) :
    ∃ a b : ℕ, N ≤ a ∧ a < b ∧
      ∀ (A : Type) [NormedCommRing A] [CompleteSpace A] (f : collarRing D t →+* A),
        (∀ (x : collarRing D t) (n : ℕ),
          (∀ V : ValuationSubring (Ω F), IsCoatom V →
            (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
            V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) →
            V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ a →
            V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ n) →
          ‖f x‖ ≤ (1 / (p : ℝ)) ^ n) →
        ∃ q : Aˣ, (q : A) ^ m = f (collarUnit D t ht : collarRing D t) := by
  obtain ⟨a, b, ha, hb, q, hq, hr, herr⟩ := h
  refine ⟨a, b, ha, hb, ?_⟩
  intro A _ _ f hnorm
  let u := collarUnit D t ht
  let v : Aˣ := Units.map f.toMonoidHom u
  let r (n : ℕ) : collarRing D t :=
    ⟨q n, hq n, fun P V hPV hx ↦ hr P V hPV hx n⟩
  have hp : (1 / (p : ℝ)) < 1 := by
    rw [one_div]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hpw (n : ℕ) : ‖f (r n) ^ m - (v : A)‖ ≤ (1 / (p : ℝ)) ^ n := by
    have h := hnorm ((r n) ^ m - (u : collarRing D t)) n
      (fun V hV hc h₁ h₂ ↦ (herr V hV hc h₁ h₂ n).1)
    rw [map_sub, map_pow] at h
    exact h
  have hd (n : ℕ) : ‖f (r (n + 1)) - f (r n)‖ ≤ (1 / (p : ℝ)) ^ n := by
    have h := hnorm (r (n + 1) - r n) n
      (fun V hV hc h₁ h₂ ↦ (herr V hV hc h₁ h₂ n).2)
    rwa [map_sub] at h
  obtain ⟨s, hs, -⟩ := exists_unit_root_of_geometric_approximation v hm (fun n ↦ f (r n))
    (by positivity) hp hpw hd
  exact ⟨s, hs⟩

/-- The overlap step of `prop:patching`. Restrict regular functions to a
complete normed algebra on the closed collar. When the valuation bounds
control its norm, all the local factors split over that algebra. -/
theorem HasCollarRoot.exists_split {p m N : ℕ} [Fact p.Prime]
    {W : ValuationSubring (Ω F)} {D : IntermediateField K₀ (Ω F)} {t : K₀}
    (h : HasCollarRoot p W D t m N) (ht : t ≠ 0) (hm : 0 < m) :
    ∀ {s : ℕ} (e : Fin s → ℕ), (∀ i, 0 < e i) → (∀ i, e i ∣ m) →
      SplitsOnCollar p W D t N e := by
  intro s e he he'
  obtain ⟨a, b, ha, hb, hroot⟩ := h.exists_unit_on_collar ht hm
  refine ⟨ht, a, b, ha, hb, ?_⟩
  intro C A _ _ _ _ _ _ f hnorm
  obtain ⟨q, hq⟩ := hroot A f hnorm
  let v : Aˣ := Units.map f.toMonoidHom (collarUnit D t ht)
  exact ⟨collarSplitProduct q v e he he' hq⟩

end SectionConjecture.Phase2
