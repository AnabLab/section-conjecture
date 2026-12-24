import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Rename
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.ScalarRestriction

/-!
# Specializing some variables of a convergent Puiseux series

Specialization of some variables of convergent Puiseux series at a point, as a ring hom; used for
the p-adic matching of trmark l.257–267 / trradius l.385–392 (putting `t = θ` and inserting the
allowed errors).

The variables are split as `A ⊕ B`. For `σ : K →+* W` into a normed field and a point
`a : A → W`, `spec σ a f : Puiseux B W` puts the `A`-variables of `f` equal to `a`: its coefficient
at `k` is the sum of `σ (f.coeff i) * mon a i_A` over the exponents `i` with `B`-part `k`.

* `spec_add`, `spec_mul`, `spec_C`, `specHom`: on the series converging absolutely at a point
  `Sum.elim a b₀` with all `b₀ y ≠ 0`, specialization is a ring hom.
* `absolute_spec`, `eval_spec`: evaluating the specialization at `b` is evaluating `f` at
  `Sum.elim a b`.
* `spec_rename_inr`: for a series in the `B`-variables only, only the coefficients are mapped.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.Specialize

open OAI.NumberTheory.Transcendence.VolumeComparison
open OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

variable {A B K W : Type*}

section Exponents

/-- Exponents on `A ⊕ B` as pairs (`B`-part, `A`-part). -/
def splitExp : (B → ℤ) × (A → ℤ) ≃ (A ⊕ B → ℤ) where
  toFun p := Sum.elim p.2 p.1
  invFun i := (fun y => i (.inr y), fun x => i (.inl x))
  left_inv _ := rfl
  right_inv i := funext fun s => by cases s <;> rfl

/-- An exponent on `A ⊕ B` with given `B`-part is determined by its `A`-part. -/
theorem elim_injective_left (k : B → ℤ) :
    Function.Injective fun m : A → ℤ => (Sum.elim m k : A ⊕ B → ℤ) :=
  fun _ _ h => funext fun x => congrFun h (Sum.inl x)

/-- Exponents on `A ⊕ B` are subtracted part by part. -/
theorem elim_sub (m m' : A → ℤ) (k k' : B → ℤ) :
    (Sum.elim m k : A ⊕ B → ℤ) - Sum.elim m' k' = Sum.elim (m - m') (k - k') :=
  funext fun s => by cases s <;> rfl

/-- An exponent on `A ⊕ B` vanishes iff both of its parts do. -/
theorem elim_eq_zero {m : A → ℤ} {k : B → ℤ} :
    (Sum.elim m k : A ⊕ B → ℤ) = 0 ↔ m = 0 ∧ k = 0 := by
  refine ⟨fun h => ⟨funext fun x => congrFun h (Sum.inl x),
    funext fun y => congrFun h (Sum.inr y)⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact Sum.elim_zero_zero

/-- Extending exponents in the `B`-variables by zero. -/
theorem pad_inr (k : B → ℤ) :
    pad (Function.Embedding.inr : B ↪ A ⊕ B) k = Sum.elim (0 : A → ℤ) k := by
  funext s
  cases s with
  | inl x => exact pad_off _ _ fun ⟨_, hy⟩ => Sum.inr_ne_inl hy
  | inr y => exact pad_apply _ _ y

/-- Reindexing `(m, k₁, m₁) ↦ (k₁, m₁, m - m₁)`, to group pairs of exponents by their sum. -/
def regroupExp : (A → ℤ) × (B → ℤ) × (A → ℤ) ≃ (B → ℤ) × (A → ℤ) × (A → ℤ) where
  toFun q := (q.2.1, q.2.2, q.1 - q.2.2)
  invFun p := (p.2.1 + p.2.2, p.1, p.2.1)
  left_inv q := by simp
  right_inv p := by simp

variable [Fintype A] [Fintype B]

/-- A monomial at a point of `A ⊕ B` splits into its `A`- and `B`-parts. -/
theorem mon_elim {M : Type*} [DivisionCommMonoid M] (x : A → M) (y : B → M) (i : A ⊕ B → ℤ) :
    mon (Sum.elim x y) i = mon x (fun s => i (.inl s)) * mon y (fun t => i (.inr t)) := by
  simp only [mon, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- `mon_elim` for an exponent given by its two parts. -/
theorem mon_elim_elim {M : Type*} [DivisionCommMonoid M] (x : A → M) (y : B → M) (m : A → ℤ)
    (k : B → ℤ) : mon (Sum.elim x y) (Sum.elim m k) = mon x m * mon y k :=
  mon_elim x y _

/-- Monomials at a point with no zero entry do not vanish. -/
theorem mon_ne_zero [NormedField W] {b₀ : B → W} (hb₀ : ∀ y, b₀ y ≠ 0) (k : B → ℤ) :
    mon b₀ k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun y _ => zpow_ne_zero _ (hb₀ y)

end Exponents

variable [Fintype A] [Fintype B] [Field K] [NormedField W]

section Spec

variable (σ : K →+* W) (a : A → W)

/-- The coefficient function of the specialization `spec σ a f`. -/
def specCoeff (f : Puiseux (A ⊕ B) K) (k : B → ℤ) : W :=
  ∑' m : A → ℤ, σ (f.coeff (Sum.elim m k)) * mon a m

omit [Fintype B] in
/-- The support of the specialization lies in the projection of the support of `f`. -/
theorem support_specCoeff_subset (f : Puiseux (A ⊕ B) K) :
    Function.support (specCoeff σ a f) ⊆ (fun i y => i (Sum.inr y)) '' f.support := by
  intro k hk
  by_contra h
  have h0 : ∀ m : A → ℤ, f.coeff (Sum.elim m k) = 0 := fun m => by
    by_contra hm
    exact h ⟨Sum.elim m k, hm, rfl⟩
  exact hk (by simp only [specCoeff, h0, map_zero, zero_mul, tsum_zero])

/-- Specialization of the `A`-variables at `a`, with coefficients mapped by `σ`. -/
def spec (f : Puiseux (A ⊕ B) K) : Puiseux B W where
  coeff := specCoeff σ a f
  isPWO_support' := (f.isPWO_support.image_of_monotone
    (f := fun (i : A ⊕ B → ℤ) (y : B) => i (Sum.inr y)) fun _ _ h y => h (Sum.inr y)).mono
    (support_specCoeff_subset σ a f)

omit [Fintype B] in
/-- The coefficients of `spec σ a f`, indexed by the `A`-part of the exponent. -/
theorem coeff_spec' (f : Puiseux (A ⊕ B) K) (k : B → ℤ) :
    (spec σ a f).coeff k = ∑' m : A → ℤ, σ (f.coeff (Sum.elim m k)) * mon a m := rfl

omit [Fintype B] in
/-- The coefficients of `spec σ a f`: sums over the exponents with `B`-part `k`. -/
theorem coeff_spec (f : Puiseux (A ⊕ B) K) (k : B → ℤ) :
    (spec σ a f).coeff k = ∑' i : {i : A ⊕ B → ℤ // (fun y => i (.inr y)) = k},
      σ (f.coeff i) * mon a (fun x => i.1 (.inl x)) := by
  let e : (A → ℤ) ≃ {i : A ⊕ B → ℤ // (fun y => i (.inr y)) = k} :=
    { toFun := fun m => ⟨Sum.elim m k, rfl⟩
      invFun := fun i x => i.1 (.inl x)
      left_inv := fun _ => rfl
      right_inv := fun i => Subtype.ext (funext fun s => by
        cases s with
        | inl x => rfl
        | inr y => exact (congrFun i.2 y).symm) }
  exact e.tsum_eq fun i => σ (f.coeff i) * mon a fun x => i.1 (.inl x)

/-- The terms of the specialization at `b` are sums of terms of `f` at `Sum.elim a b`. -/
theorem term_spec (b : B → W) (f : Puiseux (A ⊕ B) K) (k : B → ℤ) :
    term (RingHom.id W) b (spec σ a f) k = ∑' m, term σ (Sum.elim a b) f (Sum.elim m k) := by
  simp only [term, RingHom.id_apply, coeff_spec', mon_elim_elim, ← mul_assoc]
  exact tsum_mul_right.symm

/-- The specialization of a constant. -/
theorem spec_C (c : K) :
    spec σ a (HahnSeries.C c : Puiseux (A ⊕ B) K) = HahnSeries.C (σ c) := by
  ext k
  rw [coeff_spec', tsum_eq_single (0 : A → ℤ), mon_zero, mul_one, HahnSeries.C_apply,
    HahnSeries.C_apply]
  · by_cases hk : k = 0
    · rw [hk, Sum.elim_zero_zero, HahnSeries.coeff_single_same, HahnSeries.coeff_single_same]
    · rw [HahnSeries.coeff_single_of_ne (mt (fun h => (elim_eq_zero.mp h).2) hk),
        HahnSeries.coeff_single_of_ne hk, map_zero]
  · intro m hm
    rw [HahnSeries.C_apply,
      HahnSeries.coeff_single_of_ne (mt (fun h => (elim_eq_zero.mp h).1) hm), map_zero, zero_mul]

/-- The specialization of `1`. -/
theorem spec_one : spec σ a (1 : Puiseux (A ⊕ B) K) = 1 := by
  have h := spec_C (B := B) σ a 1
  rwa [HahnSeries.C_one, map_one, HahnSeries.C_one] at h

omit [Fintype B] in
/-- The specialization of `0`. -/
theorem spec_zero : spec σ a (0 : Puiseux (A ⊕ B) K) = 0 := by
  ext k
  simp [coeff_spec']

omit [Fintype B] in
/-- Series in the `B`-variables only: specialization just maps the coefficients. -/
theorem spec_rename_inr (g : Puiseux B K) :
    spec σ a (rename (Function.Embedding.inr : B ↪ A ⊕ B) g) = up σ g := by
  ext k
  rw [coeff_spec', tsum_eq_single (0 : A → ℤ), ← pad_inr, coeff_rename, mon_zero, mul_one,
    coeff_up]
  intro m hm
  rw [coeff_rename_off, map_zero, zero_mul]
  rintro ⟨k', hk'⟩
  rw [pad_inr] at hk'
  exact hm (funext fun x => (congrFun hk' (Sum.inl x)).symm)

omit [Fintype A] [Fintype B] in
/-- Extending exponents in the `A`-variables by zero. -/
theorem pad_inl (m : A → ℤ) :
    pad (Function.Embedding.inl : A ↪ A ⊕ B) m = Sum.elim m (0 : B → ℤ) := by
  funext s
  cases s with
  | inl x => exact pad_apply _ _ x
  | inr y => exact pad_off _ _ fun ⟨_, hx⟩ => Sum.inl_ne_inr hx

omit [Fintype B] in
/-- For series in the `A`-variables only, the specialization is the constant `eval σ a g`. -/
theorem spec_rename_inl (g : Puiseux A K) :
    spec σ a (rename (Function.Embedding.inl : A ↪ A ⊕ B) g) = HahnSeries.C (eval σ a g) := by
  ext k
  rw [coeff_spec', HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hk : k = 0
  · subst hk
    rw [ite_eq_left_of_eq_true _ _ (eq_self _), eval]
    refine tsum_congr fun m => ?_
    rw [← pad_inl, coeff_rename, term]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
    refine (tsum_congr fun m => ?_).trans tsum_zero
    rw [coeff_rename_off, map_zero, zero_mul]
    rintro ⟨m', hm'⟩
    rw [pad_inl] at hm'
    exact hk (funext fun y => (congrFun hm' (Sum.inr y)).symm)

variable {σ a}

/-- The terms of `f` with fixed `B`-exponent are absolutely summable. -/
theorem summable_norm_fiber {b : B → W} {f : Puiseux (A ⊕ B) K}
    (hf : Absolute σ (Sum.elim a b) f) (k : B → ℤ) :
    Summable fun m : A → ℤ => ‖term σ (Sum.elim a b) f (Sum.elim m k)‖ :=
  hf.summable.comp_injective (elim_injective_left k)

/-- The specialization converges absolutely at `b` if `f` does at `Sum.elim a b`. -/
theorem absolute_spec {b : B → W} {f : Puiseux (A ⊕ B) K} (hf : Absolute σ (Sum.elim a b) f) :
    Absolute (RingHom.id W) b (spec σ a f) where
  regular k hk y hy := by
    obtain ⟨i, hi, rfl⟩ := support_specCoeff_subset σ a f hk
    exact hf.regular i hi (Sum.inr y) hy
  summable := by
    refine ((splitExp.summable_iff.mpr hf.summable).prod).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun k => ?_
    rw [term_spec]
    exact norm_tsum_le_tsum_norm (summable_norm_fiber hf k)

/-- The terms of the specialization at `b` sum to the value of `f` at `Sum.elim a b`. -/
theorem hasSum_term_spec [CompleteSpace W] {b : B → W} {f : Puiseux (A ⊕ B) K}
    (hf : Absolute σ (Sum.elim a b) f) :
    HasSum (term (RingHom.id W) b (spec σ a f)) (eval σ (Sum.elim a b) f) := by
  refine (splitExp.hasSum_iff.mpr hf.hasSum).prod_fiberwise fun k => ?_
  rw [term_spec]
  exact (summable_norm_fiber hf k).of_norm.hasSum

/-- Evaluating the specialization at `b` is evaluating `f` at `Sum.elim a b`. -/
theorem eval_spec [CompleteSpace W] {b : B → W} {f : Puiseux (A ⊕ B) K}
    (hf : Absolute σ (Sum.elim a b) f) :
    eval (RingHom.id W) b (spec σ a f) = eval σ (Sum.elim a b) f :=
  (hasSum_term_spec hf).tsum_eq

/-- Series in the `B`-variables are determined by their terms at a point with no zero entry. -/
theorem ext_term {b₀ : B → W} (hb₀ : ∀ y, b₀ y ≠ 0) {F G : Puiseux B W}
    (h : ∀ k, term (RingHom.id W) b₀ F k = term (RingHom.id W) b₀ G k) : F = G := by
  ext k
  exact mul_right_cancel₀ (mon_ne_zero hb₀ k) (h k)

/-- Specialization is additive on series converging absolutely at `Sum.elim a b₀`. -/
theorem spec_add [CompleteSpace W] {b₀ : B → W} (hb₀ : ∀ y, b₀ y ≠ 0)
    {f g : Puiseux (A ⊕ B) K} (hf : Absolute σ (Sum.elim a b₀) f)
    (hg : Absolute σ (Sum.elim a b₀) g) : spec σ a (f + g) = spec σ a f + spec σ a g := by
  refine ext_term hb₀ fun k => ?_
  simp only [term_add, term_spec]
  exact (summable_norm_fiber hf k).of_norm.tsum_add (summable_norm_fiber hg k).of_norm

/-- Specialization is multiplicative on series converging absolutely at `Sum.elim a b₀`. -/
theorem spec_mul [CompleteSpace W] {b₀ : B → W} (hb₀ : ∀ y, b₀ y ≠ 0)
    {f g : Puiseux (A ⊕ B) K} (hf : Absolute σ (Sum.elim a b₀) f)
    (hg : Absolute σ (Sum.elim a b₀) g) : spec σ a (f * g) = spec σ a f * spec σ a g := by
  refine ext_term hb₀ fun k => ?_
  -- The pairs of exponents whose `B`-parts add up to `k`, as `(k₁, m₁, m₂)`.
  have hinj : Function.Injective fun p : (B → ℤ) × (A → ℤ) × (A → ℤ) =>
      ((Sum.elim p.2.1 p.1 : A ⊕ B → ℤ), (Sum.elim p.2.2 (k - p.1) : A ⊕ B → ℤ)) := by
    rintro ⟨k₁, m₁, m₂⟩ ⟨k₁', m₁', m₂'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    have e₁ : k₁ = k₁' := funext fun y => congrFun h₁ (Sum.inr y)
    have e₂ : m₁ = m₁' := funext fun x => congrFun h₁ (Sum.inl x)
    have e₃ : m₂ = m₂' := funext fun x => congrFun h₂ (Sum.inl x)
    rw [e₁, e₂, e₃]
  have hs' := (hf.summable.mul_norm hg.summable).comp_injective hinj
  have hs : Summable fun p : (B → ℤ) × (A → ℤ) × (A → ℤ) =>
      ‖term σ (Sum.elim a b₀) f (Sum.elim p.2.1 p.1) *
        term σ (Sum.elim a b₀) g (Sum.elim p.2.2 (k - p.1))‖ := hs'
  obtain ⟨Q, hQ⟩ := hs.of_norm
  -- Grouped by `k₁`: the coefficient of the product of the specializations.
  have h₂ : HasSum (fun k₁ => term (RingHom.id W) b₀ (spec σ a f) k₁ *
      term (RingHom.id W) b₀ (spec σ a g) (k - k₁)) Q := by
    refine hQ.prod_fiberwise fun k₁ => ?_
    rw [term_spec, term_spec]
    have h₃ := (summable_norm_fiber hf k₁).of_norm.hasSum
    have h₄ := (summable_norm_fiber hg (k - k₁)).of_norm.hasSum
    have h₅ := summable_mul_of_summable_norm (summable_norm_fiber hf k₁)
      (summable_norm_fiber hg (k - k₁))
    exact (h₃.mul h₄ h₅ :)
  -- Grouped by `m₁ + m₂`: the coefficient of the specialization of the product.
  have h₁ : HasSum (fun m => term σ (Sum.elim a b₀) (f * g) (Sum.elim m k)) Q := by
    refine (regroupExp.hasSum_iff.mpr hQ).prod_fiberwise fun m => ?_
    have h₃ := (splitExp.hasSum_iff (f := fun i => term σ (Sum.elim a b₀) f i *
      term σ (Sum.elim a b₀) g (Sum.elim m k - i))).mpr (hf.term_mul hg (Sum.elim m k))
    have h₄ : ((fun i => term σ (Sum.elim a b₀) f i *
        term σ (Sum.elim a b₀) g (Sum.elim m k - i)) ∘ splitExp) = fun c =>
        term σ (Sum.elim a b₀) f (Sum.elim c.2 c.1) *
          term σ (Sum.elim a b₀) g (Sum.elim (m - c.2) (k - c.1)) := by
      funext c
      exact congrArg (term σ (Sum.elim a b₀) f (Sum.elim c.2 c.1) * term σ (Sum.elim a b₀) g ·)
        (elim_sub m c.2 k c.1)
    rw [h₄] at h₃
    exact h₃
  rw [term_spec, h₁.tsum_eq]
  exact h₂.unique ((absolute_spec hf).term_mul (absolute_spec hg) k)

end Spec

/-- Specialization of the `A`-variables at `a`, as a ring hom on the series converging absolutely
at `Sum.elim a b₀`, where `b₀` has no zero entry. -/
def specHom [CompleteSpace W] (σ : K →+* W) (a : A → W) {b₀ : B → W} (hb₀ : ∀ y, b₀ y ≠ 0) :
    absoluteRing σ (Sum.elim a b₀) →+* Puiseux B W where
  toFun f := spec σ a f.1
  map_one' := spec_one σ a
  map_mul' f g := spec_mul hb₀ f.2 g.2
  map_zero' := spec_zero σ a
  map_add' f g := spec_add hb₀ f.2 g.2

/-- `specHom` is `spec` on the underlying series. -/
@[simp]
theorem specHom_apply [CompleteSpace W] (σ : K →+* W) (a : A → W) {b₀ : B → W}
    (hb₀ : ∀ y, b₀ y ≠ 0) (f : absoluteRing σ (Sum.elim a b₀)) :
    specHom σ a hb₀ f = spec σ a f.1 := rfl

end SectionConjecture.LogBound.Specialize
