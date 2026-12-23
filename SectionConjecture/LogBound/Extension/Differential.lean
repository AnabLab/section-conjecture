import SectionConjecture.LogBound.Extension.Relift

/-!
# Differentiating fixed changes of coordinates

For §§10–12 the limit at the origin must involve only coefficients in
the original field. We work with a prescribed k-linear space of allowed
derivatives. The space can be smaller on the base than on the total group.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Vertical

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {S : Submodule k L} {f g : ℕ → L} {a b : L}

/-- The value at the origin is k-rational, and the factorial difference
quotient tends to an element of S. -/
structure First (S : Submodule k L) (f : ℕ → L) (a : L) : Prop where
  rational : ∃ c : k, algebraMap k L c = a
  value : Tendsto f atTop (𝓝 a)
  slope : ∃ z ∈ S, Tendsto (fun n => (f n - a) / (n.factorial : L)) atTop (𝓝 z)

namespace First

theorem congr (hf : First S f a) (e : f =ᶠ[atTop] g) : First S g a := by
  obtain ⟨z, hz, ht⟩ := hf.slope
  refine ⟨hf.rational, hf.value.congr' e, z, hz, ht.congr' ?_⟩
  filter_upwards [e] with i hi
  rw [hi]

theorem one : First S (fun _ => 1) 1 := by
  refine ⟨⟨1, map_one _⟩, tendsto_const_nhds, 0, S.zero_mem, ?_⟩
  simpa only [sub_self, zero_div] using (tendsto_const_nhds (x := (0 : L)) (f := atTop (α := ℕ)))

theorem add (hf : First S f a) (hg : First S g b) : First S (fun n => f n + g n) (a + b) := by
  obtain ⟨c, hc⟩ := hf.rational
  obtain ⟨d, hd⟩ := hg.rational
  obtain ⟨z, hz, ht⟩ := hf.slope
  obtain ⟨w, hw, hu⟩ := hg.slope
  refine ⟨⟨c + d, by rw [map_add, hc, hd]⟩, hf.value.add hg.value,
    z + w, S.add_mem hz hw, (ht.add hu).congr' ?_⟩
  filter_upwards with i
  ring

theorem mul (hf : First S f a) (hg : First S g b) : First S (fun n => f n * g n) (a * b) := by
  obtain ⟨c, hc⟩ := hf.rational
  obtain ⟨d, hd⟩ := hg.rational
  obtain ⟨z, hz, ht⟩ := hf.slope
  obtain ⟨w, hw, hu⟩ := hg.slope
  refine ⟨⟨c * d, by rw [map_mul, hc, hd]⟩, hf.value.mul hg.value,
    b * z + a * w, ?_, ((hg.value.mul ht).add ((tendsto_const_nhds (x := a)).mul hu)).congr' ?_⟩
  · simpa only [Algebra.smul_def, hc, hd] using S.add_mem (S.smul_mem d hz) (S.smul_mem c hw)
  · filter_upwards with i
    ring

theorem pow (hf : First S f a) (j : ℕ) : First S (fun n => f n ^ j) (a ^ j) := by
  induction j with
  | zero => simpa using (one (S := S))
  | succ j ih => simpa only [pow_succ] using ih.mul hf

theorem inv (hf : First S f a) (ha : a ≠ 0) : First S (fun n => (f n)⁻¹) a⁻¹ := by
  obtain ⟨c, hc⟩ := hf.rational
  obtain ⟨z, hz, ht⟩ := hf.slope
  refine ⟨⟨c⁻¹, by rw [map_inv₀, hc]⟩, hf.value.inv₀ ha, -(a * a)⁻¹ * z, ?_,
    (((hf.value.mul (tendsto_const_nhds (x := a))).inv₀ (mul_ne_zero ha ha)).neg.mul ht).congr' ?_⟩
  · simpa only [Algebra.smul_def, map_neg, map_inv₀, map_mul, hc] using
      S.smul_mem (-(c * c)⁻¹) hz
  · filter_upwards [hf.value.eventually (eventually_ne_nhds ha)] with i hi
    rw [div_eq_mul_inv, div_eq_mul_inv]
    field_simp
    ring

theorem div (hf : First S f a) (hg : First S g b) (hb : b ≠ 0) :
    First S (fun n => f n / g n) (a / b) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hb)

end First

variable {R : Type} [CommRing R] [Algebra k R] {u : ℕ → R →ₐ[k] L} {o : R →ₐ[k] L}

/-- First-order control of all regular functions on one affine scheme. -/
def Along (S : Submodule k L) (u : ℕ → R →ₐ[k] L) (o : R →ₐ[k] L) : Prop :=
  ∀ r, First S (fun n => u n r) (o r)

/-- Passing to a principal neighborhood preserves the same k-linear
space of derivatives. Values outside the neighborhood can be filled
by evaluation at the origin. -/
theorem Along.localize (hu : Along S u o) (d : R) (hd : o d ≠ 0) :
    ∃ v : ℕ → Localization.Away d →ₐ[k] L, Along S v (away o d hd) ∧
      ∀ᶠ j in atTop, (v j).comp (IsScalarTower.toAlgHom k R (Localization.Away d)) = u j := by
  classical
  let v (j : ℕ) := if h : u j d ≠ 0 then away (u j) d h else away o d hd
  have hv : ∀ᶠ j in atTop, (v j).comp (IsScalarTower.toAlgHom k R (Localization.Away d)) = u j := by
    filter_upwards [(hu d).value.eventually (eventually_ne_nhds hd)] with j hj
    rw [show v j = _ from dite_eq_left hj]
    exact AlgHom.ext fun r => away_apply _ _ hj r
  refine ⟨v, ?_, hv⟩
  intro t
  obtain ⟨m, r, hr⟩ := IsLocalization.Away.surj d t
  have he (x : R →ₐ[k] L) (y : Localization.Away d →ₐ[k] L)
      (hy : y.comp (IsScalarTower.toAlgHom k R (Localization.Away d)) = x) (hx : x d ≠ 0) :
      x r / x d ^ m = y t := by
    have he' (a : R) : y (algebraMap R (Localization.Away d) a) = x a := DFunLike.congr_fun hy a
    have ht := congrArg y hr
    rw [map_mul, map_pow, he', he'] at ht
    exact (eq_div_iff (pow_ne_zero _ hx)).mpr ht |>.symm
  rw [← he o (away o d hd) (AlgHom.ext fun r => away_apply _ _ hd r) hd]
  refine ((hu r).div ((hu d).pow _) (pow_ne_zero _ hd)).congr ?_
  filter_upwards [hv, (hu d).value.eventually (eventually_ne_nhds hd)] with j hj h
  exact he _ _ hj h

open MvPolynomial

/-- A point of the product chart, with base coordinate x and vertical
entries y. -/
def productEval {F : Type} [Field F] [Algebra k F] {ι : Type}
    (x : R →ₐ[k] F) (y : ι → F) : MvPolynomial ι R →ₐ[k] F where
  toRingHom := eval₂Hom x.toRingHom y
  commutes' c := by
    change eval₂Hom x.toRingHom y (algebraMap k (MvPolynomial ι R) c) = _
    rw [MvPolynomial.algebraMap_apply, eval₂Hom_C]
    exact x.commutes c

theorem productEval_C {ι : Type} (x : R →ₐ[k] L) (y : ι → L) (a : R) :
    productEval x y (C a) = x a := eval₂Hom_C _ _ _

theorem productEval_X {ι : Type} (x : R →ₐ[k] L) (y : ι → L) (i : ι) :
    productEval x y (X i) = y i := by
  change eval₂ x.toRingHom y (X i) = _
  simp

/-- The derivatives on the product are controlled by those on the
base and the individual vertical entries. -/
theorem Along.product (hu : Along S u o) {ι : Type} (y : ℕ → ι → L)
    (hy : ∀ i, First S (fun j => y j i) 0) :
    Along S (fun j => productEval (u j) (y j)) (productEval o 0) := by
  intro t
  induction t using MvPolynomial.induction_on with
  | C r =>
    simp only [productEval_C]
    exact hu r
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, productEval_X, Pi.zero_apply]
    exact hp.mul (hy i)

end
end SectionConjecture.LogBound.Vertical
