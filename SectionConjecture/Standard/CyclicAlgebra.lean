import Mathlib.Algebra.Central.Defs
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Cyclic algebras and Wedderburn's norm criterion

Let `L/K` be a field extension, `σ ∈ Aut(L/K)` with `σ ^ (m + 1) = 1` and `a ∈ K`. The cyclic
algebra `(L/K, σ, a) = ⊕_{i ≤ m} L uⁱ`, with `uᵐ⁺¹ = a` and `u x = σ(x) u`, is realized here as
the commutant, in `End_K(L^{m+1})`, of the right multiplications of `(L/K, σ, a)` on itself
(coordinates: `v ↔ ∑ vᵢ uⁱ`). The commutant of the right regular representation is the left
regular representation, so `f ↦ f(1)` is a `K`-linear bijection onto `L^{m+1}`; the ring axioms
come for free.

When `σ` generates `Gal(L/K)` and `[L : K] = m + 1`, this algebra is central, and Wedderburn's
norm criterion holds: if no `aⁱ` with `0 < i < m + 1` is a norm from `L`, it is a division
algebra. The proof (R. S. Pierce, *Associative Algebras*, GTM 88, §15.1) is linear algebra: a
proper nonzero left ideal would be an `L`-vector space of dimension `0 < r < m + 1` on which
left multiplication by `u` is `σ`-semilinear with `(m + 1)`-st power `a`, and the determinant of
its matrix `M` satisfies `N_{L/K}(det M) = ∏ σⁱ(det M) = aʳ`.
-/

namespace SectionConjecture.Standard

open Module Finset Matrix

section Semilinear

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {V : Type*} [AddCommGroup V] [Module L V] [FiniteDimensional L V]

/-- If `T` is `τ`-semilinear on a finite-dimensional `L`-vector space `V`, `τ ^ n = 1` and
`T ^ n` is multiplication by `b`, then `b ^ dim V = ∏_{i < n} τⁱ(d)` for some `d` (the
determinant of the matrix of `T` in a basis). -/
theorem exists_prod_pow_apply_eq_pow_finrank (τ : L ≃ₐ[K] L) (T : V →ₛₗ[(τ : L →+* L)] V)
    (n : ℕ) (hτ : τ ^ n = 1) (b : L) (hT : ∀ v, T^[n] v = b • v) :
    ∃ d : L, ∏ i ∈ range n, (τ ^ i) d = b ^ finrank L V := by
  classical
  set r := finrank L V
  let B := Module.finBasis L V
  let M : Matrix (Fin r) (Fin r) L := fun i j => B.equivFun (T (B j)) i
  have hM : ∀ v, B.equivFun (T v) = M *ᵥ (fun j => τ (B.equivFun v j)) := by
    intro v
    have hv : T v = ∑ j, τ (B.equivFun v j) • T (B j) := by
      conv_lhs => rw [← B.sum_equivFun v]
      rw [map_sum]
      exact sum_congr rfl fun j _ => map_smulₛₗ T _ _
    ext i
    rw [hv, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      M]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have key : ∀ k, ∃ P : Matrix (Fin r) (Fin r) L, P.det = ∏ i ∈ range k, (τ ^ i) M.det ∧
      ∀ v, B.equivFun (T^[k] v) = P *ᵥ (fun j => (τ ^ k) (B.equivFun v j)) := by
    intro k
    induction k with
    | zero => exact ⟨1, (by simp), fun v => (by simp)⟩
    | succ k ih =>
      obtain ⟨P, hPdet, hP⟩ := ih
      refine ⟨M * P.map τ, ?_, fun v => ?_⟩
      · have hdet : (P.map τ).det = τ P.det := ((τ : L →+* L).map_det P).symm
        rw [Matrix.det_mul, hdet, hPdet, map_prod, prod_range_succ', pow_zero,
          AlgEquiv.one_apply, mul_comm]
        congr 1
        refine prod_congr rfl fun i _ => ?_
        rw [pow_succ', AlgEquiv.mul_apply]
      · rw [Function.iterate_succ_apply', hM, hP, ← Matrix.mulVec_mulVec]
        congr 1
        funext j
        simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, pow_succ',
          AlgEquiv.mul_apply]
  obtain ⟨P, hPdet, hP⟩ := key n
  have hPb : P = b • (1 : Matrix (Fin r) (Fin r) L) := by
    rw [Matrix.ext_iff_mulVec]
    intro w
    have := hP (B.equivFun.symm w)
    rw [hT, hτ] at this
    simp only [map_smul, LinearEquiv.apply_symm_apply, AlgEquiv.one_apply] at this
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    exact this.symm
  refine ⟨M.det, ?_⟩
  rw [← hPdet, hPb, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

end Semilinear

namespace CyclicAlgebra

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) (m : ℕ) (a : K)

/-- Multiplication by `c ∈ L` on `L^{m+1}`, as a `K`-linear map. In the cyclic algebra it is
left multiplication by `c`. -/
def lmul (c : L) : Module.End K (Fin (m + 1) → L) where
  toFun v := c • v
  map_add' := smul_add c
  map_smul' k v := smul_comm c k v

/-- Right multiplication by `c ∈ L` on `⊕ L uⁱ`: `x uⁱ ↦ x σⁱ(c) uⁱ`. -/
def rmul (c : L) : Module.End K (Fin (m + 1) → L) where
  toFun v i := (σ ^ (i : ℕ)) c * v i
  map_add' v w := by ext i; simp [mul_add]
  map_smul' k v := by ext i; simp [Algebra.smul_def, mul_left_comm]

/-- Right multiplication by `u` on `⊕ L uⁱ`: `x uⁱ ↦ x uⁱ⁺¹`, with `uᵐ⁺¹ = a`. -/
def rshift : Module.End K (Fin (m + 1) → L) where
  toFun v := Fin.cons (algebraMap K L a * v (Fin.last m)) fun j => v j.castSucc
  map_add' v w := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [mul_add]
  map_smul' k v := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Algebra.smul_def, mul_left_comm]

/-- Coordinatewise `σ`. -/
def sig : Module.End K (Fin (m + 1) → L) where
  toFun v i := σ (v i)
  map_add' v w := by ext i; simp
  map_smul' k v := by ext i; simp

/-- Left multiplication by `u` on `⊕ L uⁱ`: `x uⁱ ↦ σ(x) uⁱ⁺¹`. -/
def lshift : Module.End K (Fin (m + 1) → L) := rshift m a * sig σ m

/-- The cyclic algebra `(L/K, σ, a)`, as the commutant of its right multiplications. -/
def cyclicAlgebra : Subalgebra K (Module.End K (Fin (m + 1) → L)) :=
  Subalgebra.centralizer K (Set.range (rmul σ m) ∪ {rshift m a})

variable {σ m a}

@[simp] lemma lmul_apply (c : L) (v : Fin (m + 1) → L) : lmul (K := K) m c v = c • v := rfl

@[simp] lemma rmul_apply (c : L) (v : Fin (m + 1) → L) (i : Fin (m + 1)) :
    rmul σ m c v i = (σ ^ (i : ℕ)) c * v i := rfl

@[simp] lemma rshift_apply_zero (v : Fin (m + 1) → L) :
    rshift m a v 0 = algebraMap K L a * v (Fin.last m) := rfl

@[simp] lemma rshift_apply_succ (v : Fin (m + 1) → L) (j : Fin m) :
    rshift m a v j.succ = v j.castSucc := rfl

@[simp] lemma sig_apply (v : Fin (m + 1) → L) (i : Fin (m + 1)) : sig σ m v i = σ (v i) := rfl

lemma lshift_apply (v : Fin (m + 1) → L) : lshift σ m a v = rshift m a (sig σ m v) := rfl

lemma mem_cyclicAlgebra {f : Module.End K (Fin (m + 1) → L)} :
    f ∈ cyclicAlgebra σ m a ↔ (∀ c, rmul σ m c * f = f * rmul σ m c) ∧
      rshift m a * f = f * rshift m a := by
  simp [cyclicAlgebra, Subalgebra.mem_centralizer_iff, and_comm]

variable (σ m a) in
lemma lmul_mem (c : L) : lmul m c ∈ cyclicAlgebra σ m a := by
  refine mem_cyclicAlgebra.2 ⟨fun d => ?_, ?_⟩
  · refine LinearMap.ext fun v => funext fun i => ?_; simp [mul_left_comm]
  · refine LinearMap.ext fun v => funext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [mul_left_comm]

lemma sig_mul_rshift : sig σ m * rshift m a = rshift m a * sig σ m := by
  refine LinearMap.ext fun v => funext fun i => ?_; refine Fin.cases ?_ (fun j => ?_) i <;> simp

variable (a) in
lemma lshift_mem (hσ : σ ^ (m + 1) = 1) : lshift σ m a ∈ cyclicAlgebra σ m a := by
  refine mem_cyclicAlgebra.2 ⟨fun d => ?_, ?_⟩
  · refine LinearMap.ext fun v => funext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · have : σ ((σ ^ m) d) = d := by rw [← AlgEquiv.mul_apply, ← pow_succ', hσ]; rfl
      simp only [Module.End.mul_apply, lshift_apply, rmul_apply, rshift_apply_zero, sig_apply,
        Fin.val_zero, pow_zero, AlgEquiv.one_apply, Fin.val_last, map_mul, this]
      ring
    · simp [lshift_apply, pow_succ', AlgEquiv.mul_apply]
  · rw [lshift, mul_assoc (rshift m a) (sig σ m) (rshift m a), sig_mul_rshift]

lemma lshift_smul (c : L) (v : Fin (m + 1) → L) :
    lshift σ m a (c • v) = σ c • lshift σ m a v := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [lshift_apply, mul_left_comm]

lemma rshift_single_castSucc (j : Fin m) (c : L) :
    rshift m a (Pi.single j.castSucc c) = Pi.single j.succ c := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [(Fin.castSucc_lt_last j).ne', Fin.succ_ne_zero]
  · simp [Pi.single_apply]

lemma rshift_single_last (c : L) :
    rshift m a (Pi.single (Fin.last m) c) = Pi.single 0 (algebraMap K L a * c) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [(Fin.castSucc_lt_last i).ne, Fin.succ_ne_zero]

lemma sig_single (j : Fin (m + 1)) (c : L) : sig σ m (Pi.single j c) = Pi.single j (σ c) := by
  ext i; by_cases h : i = j <;> simp [h]

lemma rmul_single_zero (c x : L) : rmul σ m c (Pi.single 0 x) = Pi.single 0 (c * x) := by
  ext i; by_cases h : i = 0 <;> simp [h]

lemma lshift_pow_single_zero (c : L) :
    ∀ k (hk : k ≤ m), (lshift σ m a ^ k) (Pi.single 0 c) = Pi.single ⟨k, by omega⟩ ((σ ^ k) c)
  | 0, _ => by simp
  | k + 1, hk => by
    rw [pow_succ', Module.End.mul_apply, lshift_pow_single_zero c k (by omega)]
    have e : (⟨k, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨k, by omega⟩ := rfl
    rw [e, lshift_apply, sig_single, rshift_single_castSucc, pow_succ', AlgEquiv.mul_apply]
    rfl

lemma rshift_pow_single_zero (c : L) :
    ∀ k (hk : k ≤ m), (rshift m a ^ k) (Pi.single 0 c) = Pi.single ⟨k, by omega⟩ c
  | 0, _ => by simp
  | k + 1, _ => by
    rw [pow_succ', Module.End.mul_apply, rshift_pow_single_zero c k (by omega)]
    have e : (⟨k, by omega⟩ : Fin (m + 1)) = Fin.castSucc ⟨k, by omega⟩ := rfl
    rw [e, rshift_single_castSucc]
    rfl

/-- An element of the cyclic algebra is determined by its value at `1 = Pi.single 0 1`. -/
lemma eq_zero_of_apply_single {f : Module.End K (Fin (m + 1) → L)}
    (hf : f ∈ cyclicAlgebra σ m a) (h : f (Pi.single 0 1) = 0) : f = 0 := by
  obtain ⟨hr, hs⟩ := mem_cyclicAlgebra.1 hf
  apply LinearMap.pi_ext
  intro j c
  have e : Pi.single j c =
      (rshift m a ^ (j : ℕ) * rmul σ m c : Module.End K (Fin (m + 1) → L)) (Pi.single 0 1) := by
    rw [Module.End.mul_apply, rmul_single_zero, mul_one,
      rshift_pow_single_zero c j (by omega)]
  have hc : Commute (rshift m a ^ (j : ℕ) * rmul σ m c) f :=
    ((Commute.pow_left hs _).mul_left (hr c))
  rw [e, ← Module.End.mul_apply, ← hc.eq, Module.End.mul_apply, h, map_zero, LinearMap.zero_apply]

lemma sum_mem_cyclicAlgebra (hσ : σ ^ (m + 1) = 1) (v : Fin (m + 1) → L) :
    ∑ j, lmul m (v j) * lshift σ m a ^ (j : ℕ) ∈ cyclicAlgebra σ m a :=
  Subalgebra.sum_mem _ fun _ _ =>
    mul_mem (lmul_mem σ m a _) (pow_mem (lshift_mem a hσ) _)

lemma sum_apply_single (v : Fin (m + 1) → L) :
    (∑ j, lmul m (v j) * lshift σ m a ^ (j : ℕ) : Module.End K (Fin (m + 1) → L))
      (Pi.single 0 1) = v := by
  rw [LinearMap.sum_apply]
  conv_rhs => rw [← Finset.univ_sum_single v]
  refine sum_congr rfl fun j _ => ?_
  rw [Module.End.mul_apply, lshift_pow_single_zero 1 j (by omega), map_one, lmul_apply]
  ext i; by_cases h : i = j <;> simp [h]

variable (σ m a) in
/-- Evaluation at `1`, a `K`-linear bijection from the cyclic algebra onto `L^{m+1}`. -/
def eval : cyclicAlgebra σ m a →ₗ[K] Fin (m + 1) → L where
  toFun f := (f : Module.End K (Fin (m + 1) → L)) (Pi.single 0 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma eval_bijective (hσ : σ ^ (m + 1) = 1) : Function.Bijective (eval σ m a) := by
  refine ⟨fun f g hfg => Subtype.ext (sub_eq_zero.1 ?_), fun v => ?_⟩
  · refine eq_zero_of_apply_single (sub_mem f.2 g.2) ?_
    simpa [eval, sub_eq_zero] using hfg
  · exact ⟨⟨_, sum_mem_cyclicAlgebra hσ v⟩, sum_apply_single v⟩

lemma finrank_cyclicAlgebra (hσ : σ ^ (m + 1) = 1) [FiniteDimensional K L] :
    finrank K (cyclicAlgebra σ m a) = (m + 1) * finrank K L := by
  rw [(LinearEquiv.ofBijective _ (eval_bijective hσ)).finrank_eq, Module.finrank_pi_fintype,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

lemma finiteDimensional_cyclicAlgebra (hσ : σ ^ (m + 1) = 1) [FiniteDimensional K L] :
    FiniteDimensional K (cyclicAlgebra σ m a) :=
  (LinearEquiv.ofBijective _ (eval_bijective hσ)).symm.finiteDimensional

lemma lshift_pow_eq (hσ : σ ^ (m + 1) = 1) :
    lshift σ m a ^ (m + 1) = lmul m (algebraMap K L a) := by
  refine sub_eq_zero.1 (eq_zero_of_apply_single
    (sub_mem (pow_mem (lshift_mem a hσ) _) (lmul_mem σ m a _)) ?_)
  rw [LinearMap.sub_apply, sub_eq_zero, pow_succ', Module.End.mul_apply,
    lshift_pow_single_zero 1 m le_rfl, map_one, lmul_apply]
  have e : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
  rw [e, lshift_apply, sig_single, map_one, rshift_single_last, mul_one]
  ext i; by_cases h : i = 0 <;> simp [h]

/-- The cyclic algebra of a generator of `Gal(L/K)` is central. -/
theorem isCentral [FiniteDimensional K L] [IsGalois K L]
    (hgen : ∀ g, g ∈ Subgroup.zpowers σ) (hσ : orderOf σ = m + 1) :
    Algebra.IsCentral K (cyclicAlgebra σ m a) := by
  have hσn : σ ^ (m + 1) = 1 := hσ ▸ pow_orderOf_eq_one σ
  refine ⟨fun z hz => ?_⟩
  rw [Subalgebra.mem_center_iff] at hz
  obtain ⟨hr, hs⟩ := mem_cyclicAlgebra.1 z.2
  set ξ := (z : Module.End K (Fin (m + 1) → L)) (Pi.single 0 1) with hξ
  have h1 : ∀ (c : L) (i : Fin (m + 1)), (σ ^ (i : ℕ)) c * ξ i = c * ξ i := by
    intro c i
    have := congrArg
      (fun f : cyclicAlgebra σ m a => (f : Module.End K (Fin (m + 1) → L)) (Pi.single 0 1))
      (hz ⟨lmul m c, lmul_mem σ m a c⟩)
    simp only [Subalgebra.coe_mul, Module.End.mul_apply, lmul_apply] at this
    have e : c • (Pi.single 0 1 : Fin (m + 1) → L) = rmul σ m c (Pi.single 0 1) := by
      rw [rmul_single_zero, mul_one]
      ext i; by_cases h : i = 0 <;> simp [h]
    rw [e, ← Module.End.mul_apply, ← hr c, Module.End.mul_apply] at this
    exact (congrFun this i).symm
  have h2 : ∀ i : Fin (m + 1), i ≠ 0 → ξ i = 0 := by
    intro i hi
    have hne : σ ^ (i : ℕ) ≠ 1 :=
      pow_ne_one_of_lt_orderOf (fun h => hi (Fin.ext h)) (by rw [hσ]; exact i.2)
    obtain ⟨c, hc⟩ : ∃ c, (σ ^ (i : ℕ)) c ≠ c := by
      by_contra! h
      exact hne (AlgEquiv.ext h)
    have h' : ((σ ^ (i : ℕ)) c - c) * ξ i = 0 := by rw [sub_mul, h1 c i, sub_self]
    exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hc)
  have hz' : (z : Module.End K (Fin (m + 1) → L)) = lmul m (ξ 0) := by
    refine sub_eq_zero.1 (eq_zero_of_apply_single (sub_mem z.2 (lmul_mem σ m a (ξ 0))) ?_)
    rw [LinearMap.sub_apply, sub_eq_zero, lmul_apply, ← hξ]
    ext i
    by_cases h : i = 0
    · subst h; simp
    · simp [h, h2 i h]
  have h3 : σ (ξ 0) = ξ 0 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [zero_add, pow_one] at hσn
      rw [hσn]; rfl
    · have := congrArg
        (fun f : cyclicAlgebra σ m a => (f : Module.End K (Fin (m + 1) → L)) (Pi.single 0 1))
        (hz ⟨lshift σ m a, lshift_mem a hσn⟩)
      simp only [Subalgebra.coe_mul, Module.End.mul_apply, hz', lmul_apply] at this
      rw [lshift_smul] at this
      have h := lshift_pow_single_zero (σ := σ) (a := a) (1 : L) 1 hm
      rw [pow_one, pow_one, map_one] at h
      rw [h] at this
      simpa using congrFun this ⟨1, by omega⟩
  have h4 : ξ 0 ∈ (⊥ : IntermediateField K L) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro g
    have hle : Subgroup.zpowers σ ≤ MulAction.stabilizer (L ≃ₐ[K] L) (ξ 0) := by
      rw [Subgroup.zpowers_le]
      exact h3
    exact hle (hgen g)
  obtain ⟨k, hk⟩ := IntermediateField.mem_bot.1 h4
  refine Algebra.mem_bot.2 ⟨k, Subtype.ext ?_⟩
  rw [Subalgebra.coe_algebraMap, hz', ← hk]
  refine LinearMap.ext fun v => ?_
  rw [Module.algebraMap_end_apply, lmul_apply, algebraMap_smul]

/-- **Wedderburn's norm criterion.** If `σ` generates `Gal(L/K)`, `[L : K] = m + 1` and no `aⁱ`
with `0 < i < m + 1` is a norm from `L`, every nonzero element of `(L/K, σ, a)` is a unit. -/
theorem isUnit_or_eq_zero [FiniteDimensional K L] [IsGalois K L]
    (hgen : ∀ g, g ∈ Subgroup.zpowers σ) (hσ : orderOf σ = m + 1)
    (ha : ∀ i : ℕ, 0 < i → i < m + 1 → ∀ x : L, Algebra.norm K x ≠ a ^ i)
    (x : cyclicAlgebra σ m a) : IsUnit x ∨ x = 0 := by
  classical
  have hσn : σ ^ (m + 1) = 1 := hσ ▸ pow_orderOf_eq_one σ
  have := finiteDimensional_cyclicAlgebra (a := a) hσn
  rw [or_iff_not_imp_right]
  intro hx
  by_cases h : ∃ y : cyclicAlgebra σ m a, y ≠ 0 ∧ y * x = 0
  · exfalso
    obtain ⟨y, hy0, hyx⟩ := h
    let W : Submodule L (Fin (m + 1) → L) :=
      { carrier := {v | ∃ f : cyclicAlgebra σ m a, f * x = 0 ∧
          (f : Module.End K (Fin (m + 1) → L)) (Pi.single 0 1) = v}
        add_mem' := by
          rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
          exact ⟨f + g, by rw [add_mul, hf, hg, add_zero], rfl⟩
        zero_mem' := ⟨0, zero_mul _, rfl⟩
        smul_mem' := by
          rintro c _ ⟨f, hf, rfl⟩
          exact ⟨⟨lmul m c, lmul_mem σ m a c⟩ * f, by rw [mul_assoc, hf, mul_zero], rfl⟩ }
    have hT : ∀ v ∈ W, lshift σ m a v ∈ W := by
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨⟨lshift σ m a, lshift_mem a hσn⟩ * f, by rw [mul_assoc, hf, mul_zero], rfl⟩
    let TW : W →ₛₗ[(σ : L →+* L)] W :=
      { toFun := fun v => ⟨lshift σ m a v, hT v v.2⟩
        map_add' := fun v w => Subtype.ext (map_add _ _ _)
        map_smul' := fun c v =>
          Subtype.ext (lshift_smul (σ := σ) (a := a) c (v : Fin (m + 1) → L)) }
    have hTW : ∀ (k : ℕ) (v : W), ((TW^[k] v : W) : Fin (m + 1) → L) = (lshift σ m a ^ k) v := by
      intro k
      induction k with
      | zero => intro v; simp
      | succ k ih =>
        intro v
        rw [Function.iterate_succ_apply', pow_succ', Module.End.mul_apply, ← ih]
        rfl
    obtain ⟨d, hd⟩ := exists_prod_pow_apply_eq_pow_finrank σ TW (m + 1) hσn (algebraMap K L a)
      fun v => Subtype.ext (by rw [hTW, lshift_pow_eq hσn]; rfl)
    have hlt : finrank L W < m + 1 := by
      have htop : W ≠ ⊤ := by
        intro htop
        have hmem : (Pi.single 0 1 : Fin (m + 1) → L) ∈ W := htop ▸ Submodule.mem_top
        obtain ⟨f, hf, hfe⟩ := hmem
        have hf1 : f = 1 := by
          refine Subtype.ext (sub_eq_zero.1 (eq_zero_of_apply_single (sub_mem f.2 (one_mem _)) ?_))
          rw [LinearMap.sub_apply, hfe]
          simp
        rw [hf1, one_mul] at hf
        exact hx hf
      simpa using Submodule.finrank_lt htop
    have hpos : 0 < finrank L W := by
      rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      intro hbot
      have hmem : (y : Module.End K (Fin (m + 1) → L)) (Pi.single 0 1) ∈ W := ⟨y, hyx, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hy0 (Subtype.ext (eq_zero_of_apply_single y.2 hmem))
    apply ha (finrank L W) hpos hlt d
    apply (algebraMap K L).injective
    rw [Algebra.norm_eq_prod_automorphisms, map_pow, ← hd, ← IsCyclic.image_range_orderOf hgen,
      prod_image, hσ]
    intro i hi j hj hij
    exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) hij
  · push Not at h
    have hinj : Function.Injective (LinearMap.mulRight K x) := fun y z hyz => by
      have hyz' : (y - z) * x = 0 := (map_sub (LinearMap.mulRight K x) y z).trans
        (sub_eq_zero.2 hyz)
      by_contra hne
      exact h _ (sub_ne_zero.2 hne) hyz'
    obtain ⟨y, hy⟩ :=
      (LinearMap.injective_iff_surjective (K := K) (V := cyclicAlgebra σ m a)).1 hinj 1
    have : IsArtinianRing (cyclicAlgebra σ m a) :=
      IsArtinianRing.of_finite K (cyclicAlgebra σ m a)
    exact IsUnit.of_mul_eq_one_right y hy

end CyclicAlgebra

end SectionConjecture.Standard
