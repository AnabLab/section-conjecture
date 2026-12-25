import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-!
# Strict decrease of colength under a quadratic transform

We compare two-generated ideals before and after a point blowup. The key is
to approximate classes modulo the transformed ideal by multiples of the
exceptional parameter coming from downstairs.
-/

namespace SectionConjecture.SectionExtension

open IsLocalRing Polynomial
open scoped ENat nonZeroDivisors

universe u

section Colength

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Pulling a chain back after multiplication by a nonunit shortens the
colength. It suffices to approximate every element up to a unit modulo `J`. -/
theorem coheight_lt_of_approx [IsDomain S] (i : R →+* S) (I : Ideal R) (J : Ideal S)
    (d : S) (hd : d ≠ 0) (hdu : ¬ IsUnit d)
    (hle : I ≤ (Ideal.span {d} * J).comap i)
    (happrox : ∀ b : S, ∃ t : S, IsUnit t ∧ ∃ c ∈ J, ∃ a : R, i a = d * (t * b + c))
    (n : ℕ) (hn : Order.coheight I ≤ n) : Order.coheight J < n := by
  let f (K : Ideal S) := (Ideal.span {d} * K).comap i
  have hf : Monotone f := fun _ _ h ↦ Ideal.comap_mono (mul_le_mul_right h _)
  have hstrict {K L : Ideal S} (hk : J ≤ K) (h : K < L) : f K < f L := by
    refine lt_of_le_of_ne (hf h.le) fun e ↦ ?_
    obtain ⟨b, hb, hbk⟩ := SetLike.exists_of_lt h
    obtain ⟨t, ht, c, hc, a, ha⟩ := happrox b
    have hu : a ∈ f L :=
      Ideal.mem_span_singleton_mul.mpr
        ⟨_, L.add_mem (L.mul_mem_left t hb) (h.le (hk hc)), ha.symm⟩
    rw [← e] at hu
    obtain ⟨z, hz, he⟩ := Ideal.mem_span_singleton_mul.mp
      (show i a ∈ Ideal.span {d} * K from hu)
    have htb : t * b ∈ K := by
      rw [mul_left_cancel₀ hd (he.trans ha)] at hz
      exact (K.add_mem_iff_left (hk hc)).mp hz
    obtain ⟨s, hs⟩ := ht.exists_left_inv
    exact hbk (by simpa [← mul_assoc, hs] using K.mul_mem_left s htb)
  have htop (K : Ideal S) : f K < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun e ↦ hdu ?_
    have h : i 1 ∈ Ideal.span {d} * K := (show (1 : R) ∈ f K by rw [e]; trivial)
    obtain ⟨t, -, ht⟩ := Ideal.mem_span_singleton_mul.mp h
    exact isUnit_iff_dvd_one.mpr ⟨t, ((ht.trans (map_one i))).symm⟩
  have hs : ∀ (p : LTSeries (Ideal S)), J ≤ p.head → p.length + 1 ≤ n := by
    intro p hp
    let q := LTSeries.mk p.length (fun j ↦ f (p j))
      (fun j k h ↦ hstrict (hp.trans (p.head_le j)) (p.strictMono h))
    let l := q.snoc ⊤ (htop p.last)
    have h : I ≤ l.head := by
      rw [show l.head = q.head from RelSeries.head_snoc q ⊤ (htop p.last)]
      exact hle.trans (hf hp)
    have ht := (Order.length_le_coheight h).trans hn
    exact_mod_cast (show ((p.length + 1 : ℕ) : ℕ∞) ≤ n from ht)
  have hpos : 0 < n := hs (.singleton _ J) le_rfl
  suffices Order.coheight J ≤ ((n - 1 : ℕ) : ℕ∞) from
    this.trans_lt (by exact_mod_cast Nat.sub_lt hpos Nat.one_pos)
  exact Order.coheight_le_iff.mpr fun p hp ↦ by
    exact_mod_cast Nat.le_sub_one_of_lt (hs p hp)

/-- The colength of an ideal in a local Noetherian ring is finite exactly when
the quotient is Artinian. -/
theorem coheight_ne_top_iff_artinian [IsNoetherianRing R] (I : Ideal R) :
    Order.coheight I ≠ ⊤ ↔ IsArtinianRing (R ⧸ I) := by
  rw [← Module.length_quotient, Module.length_ne_top_iff, isFiniteLength_iff_isNoetherian_isArtinian]
  constructor
  · intro h
    exact isArtinian_of_tower R h.2
  · intro h
    refine ⟨inferInstance, ?_⟩
    exact isArtinian_of_surjective_algebraMap (R := R ⧸ I) Ideal.Quotient.mk_surjective

/-- An ideal of finite colength in a local ring contains a power of its maximal ideal. -/
theorem exists_power_le_of_coheight [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R}
    (h : Order.coheight I ≠ ⊤) : ∃ n : ℕ, maximalIdeal R ^ n ≤ I := by
  have := (coheight_ne_top_iff_artinian I).mp h
  exact exists_maximalIdeal_pow_le_of_isArtinianRing_quotient I

/-- A relatively prime pair on a regular surface cuts out a zero-dimensional
subscheme, so the pair has finite colength. -/
theorem coheight_span_pair_ne_top [IsRegularLocalRing R] (hd : ringKrullDim R = 2)
    (a b : R) (hb : b ≠ 0) (h : IsRelPrime a b) :
    Order.coheight (Ideal.span ({a, b} : Set R)) ≠ ⊤ := by
  have : IsDomain R := IsRegularLocalRing.isDomain _
  have := IsRegularLocalRing.uniqueFactorizationMonoid R
  rw [coheight_ne_top_iff_artinian, isArtinianRing_iff_krullDimLE_zero,
    Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
  intro P hp
  have : P.IsPrime := hp.isPrime
  by_contra hm
  have hlt : P < maximalIdeal R :=
    lt_of_le_of_ne (le_maximalIdeal hp.isPrime.ne_top) fun he ↦ hm (he ▸ maximalIdeal.isMaximal R)
  have he : (maximalIdeal R).height ≤ 2 := by
    have hc := Ideal.height_le_ringKrullDim_of_isPrime (I := maximalIdeal R)
    rw [hd] at hc
    exact WithBot.coe_le_coe.mp hc
  have ha : a ∈ P := hp.le (Ideal.subset_span (by simp))
  have hb' : b ∈ P := hp.le (Ideal.subset_span (by simp))
  have h1 : P.height = 1 := by
    have hne : P.height ≠ 0 := by
      intro hzero
      rw [Ideal.height_eq_zero_iff_eq_bot.mp hzero] at hb'
      exact hb hb'
    have h2 := (Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans he
    exact le_antisymm
      ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp (by norm_num; exact h2))
      (Order.one_le_iff_ne_zero.mpr hne)
  obtain ⟨y, hy⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h1
  apply hp.isPrime.ne_top
  rw [hy] at ha hb' ⊢
  exact Ideal.span_singleton_eq_top.mpr
    (h (Ideal.mem_span_singleton.mp ha) (Ideal.mem_span_singleton.mp hb'))

/-- The order of a nonzero proper ideal at the closed point. -/
theorem exists_order [IsNoetherianRing R] [IsLocalRing R] [IsDomain R]
    (I : Ideal R) (hI : I ≠ ⊥) (ht : I ≠ ⊤) :
    ∃ r : ℕ, 0 < r ∧ I ≤ maximalIdeal R ^ r ∧ ¬ I ≤ maximalIdeal R ^ (r + 1) := by
  classical
  have he : ∃ n : ℕ, ¬ I ≤ maximalIdeal R ^ (n + 1) := by
    by_contra! h
    apply hI
    rw [← Ideal.iInf_pow_eq_bot_of_isDomain _ (maximalIdeal.isMaximal R).ne_top]
    exact le_antisymm (le_iInf fun n ↦ (h n).trans (Ideal.pow_le_pow_right n.le_succ))
      (by rw [Ideal.iInf_pow_eq_bot_of_isDomain _ (maximalIdeal.isMaximal R).ne_top]; exact bot_le)
  refine ⟨Nat.find he, ?_, ?_, Nat.find_spec he⟩
  · have hut := le_maximalIdeal ht
    by_contra! h
    have hh := Nat.find_spec he
    rw [Nat.eq_zero_of_le_zero h, zero_add, pow_one] at hh
    exact hh hut
  · cases hn : Nat.find he with
    | zero => simp
    | succ n => exact not_not.mp (Nat.find_min he (show n < Nat.find he by omega))

end Colength

section Approximation

variable {R B : Type u} [CommRing R] [IsLocalRing R] [CommRing B]
    (i : R →+* B) (x y : R) (z : B)

/-- An element of the r-th power of the maximal ideal becomes, after division
by the r-th power of the exceptional parameter, a polynomial of degree at most r. -/
theorem chart_expansion (hm : maximalIdeal R = Ideal.span ({x,y} : Set R))
    (hz : i x * z = i y) {a : R} {r : ℕ} (ha : a ∈ maximalIdeal R ^ r) :
    ∃ p : R[X], p.natDegree ≤ r ∧ i a = i x ^ r * p.eval₂ i z := by
  induction r generalizing a with
  | zero => exact ⟨C a, by simp, by simp⟩
  | succ r ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro u hu v hv
      obtain ⟨p, hp, he⟩ := ih hu
      rw [hm, Ideal.mem_span_pair] at hv
      obtain ⟨c, d, rfl⟩ := hv
      let q := C c + C d * X
      have hq : q.natDegree ≤ 1 :=
        natDegree_add_le_of_degree_le (by simp) (by simpa using natDegree_C_mul_X_pow_le d 1)
      refine ⟨p * q, natDegree_mul_le_of_le hp hq, ?_⟩
      simp only [q, map_add, map_mul, he, eval₂_mul, eval₂_add, eval₂_C, eval₂_X,
        pow_succ, ← hz]
      ring
    · intro u v hu hv
      obtain ⟨p, hp, he⟩ := hu
      obtain ⟨q, hq, hf⟩ := hv
      exact ⟨p + q, natDegree_add_le_of_degree_le hp hq,
        by rw [map_add, he, hf, eval₂_add, mul_add]⟩

/-- Homogenization in the two parameters recovers a polynomial of degree at most r
after division. If all coefficients vanish modulo the maximal ideal, its homogenization
has order at least r + 1. -/
theorem chart_homogenize (hm : maximalIdeal R = Ideal.span ({x,y} : Set R))
    (hz : i x * z = i y) {p : R[X]} {r : ℕ} (hp : p.natDegree ≤ r) {s : ℕ}
    (hc : ∀ n : ℕ, p.coeff n ∈ maximalIdeal R ^ s) :
    ∃ a ∈ maximalIdeal R ^ (r + s), i a = i x ^ r * p.eval₂ i z := by
  have hx : x ∈ maximalIdeal R := hm.symm ▸ Ideal.subset_span (by simp)
  have hy : y ∈ maximalIdeal R := hm.symm ▸ Ideal.subset_span (by simp)
  refine ⟨∑ n ∈ Finset.range (r + 1), (x ^ (r - n) * y ^ n) * p.coeff n, ?_, ?_⟩
  · apply Ideal.sum_mem
    intro n hn
    have hn' : n ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [pow_add]
    refine Ideal.mul_mem_mul ?_ (hc n)
    have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow hx (r - n)) (Ideal.pow_mem_pow hy n)
    rwa [← pow_add, Nat.sub_add_cancel hn'] at h
  · rw [map_sum, eval₂_eq_sum_range' i (Nat.lt_succ_of_le hp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn' : n ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [map_mul, map_mul, map_pow, map_pow, ← hz, mul_pow]
    conv_rhs => lhs; rw [← Nat.sub_add_cancel hn', pow_add]
    ring

variable (f : B →+* (ResidueField R)[X])

private theorem chart_eval (hfz : f z = X) (hfi : ∀ r : R, f (i r) = C (residue R r))
    (p : R[X]) : f (p.eval₂ i z) = p.map (residue R) := by
  rw [hom_eval₂, hfz, show f.comp i = C.comp (residue R) from RingHom.ext hfi,
    ← eval₂_map, eval₂_C_X]

/-- The nonzero initial form of an element of order r on the exceptional line. -/
theorem chart_initial_form (hi : Function.Injective i)
    (hm : maximalIdeal R = Ideal.span ({x,y} : Set R)) (hz : i x * z = i y)
    (hfz : f z = X) (hfi : ∀ r : R, f (i r) = C (residue R r))
    {a : R} {r : ℕ} (ha : a ∈ maximalIdeal R ^ r) (ha' : a ∉ maximalIdeal R ^ (r + 1)) :
    ∃ b : B, i a = i x ^ r * b ∧ f b ≠ 0 ∧ (f b).natDegree ≤ r := by
  obtain ⟨p, hp, he⟩ := chart_expansion i x y z hm hz ha
  refine ⟨p.eval₂ i z, he, ?_, ?_⟩
  · rw [chart_eval i z f hfz hfi]
    intro h
    obtain ⟨u, hu, he'⟩ := chart_homogenize i x y z hm hz hp (s := 1) (fun n ↦ by
      rw [pow_one, ← residue_eq_zero_iff, ← coeff_map, h, coeff_zero])
    exact ha' (hi (he'.trans he.symm) ▸ hu)
  · rw [chart_eval i z f hfz hfi]
    exact natDegree_map_le.trans hp

/-- Every polynomial on the exceptional line of degree at most r is an initial form. -/
theorem lift_initial_form (hm : maximalIdeal R = Ideal.span ({x,y} : Set R))
    (hz : i x * z = i y) (hfz : f z = X) (hfi : ∀ r : R, f (i r) = C (residue R r))
    {g : (ResidueField R)[X]} {r : ℕ} (hg : g.natDegree ≤ r) :
    ∃ (a : R) (b : B), i a = i x ^ r * b ∧ f b = g := by
  obtain ⟨p, he, hp⟩ := exists_natDegree_eq_of_mem_lifts (f := residue R) (p := g)
    ((mem_lifts _).mpr (Polynomial.map_surjective _ residue_surjective g))
  obtain ⟨a, -, ha⟩ := chart_homogenize i x y z hm hz (hp.trans_le hg) (s := 0)
    (fun n ↦ by simp)
  exact ⟨a, p.eval₂ i z, ha, (chart_eval i z f hfz hfi p).trans he⟩

/-- Polynomial division on the exceptional line gives an approximation modulo
the exceptional parameter and the transformed ideal. -/
theorem approximate_mod_parameter (hm : maximalIdeal R = Ideal.span ({x,y} : Set R))
    (hz : i x * z = i y) (hfz : f z = X) (hfi : ∀ r : R, f (i r) = C (residue R r))
    (hf : Function.Surjective f) (hker : RingHom.ker f = Ideal.span {i x})
    (J : Ideal B) {r : ℕ} (u : B) (hu : u ∈ J) (hu' : f u ≠ 0) (hd : (f u).natDegree ≤ r)
    (b : B) : ∃ c ∈ J, ∃ (a : R) (v : B), i a = i x ^ r * (b + c + i x * v) := by
  let g := f b % f u
  have hg : g.natDegree ≤ r := (natDegree_le_natDegree (degree_mod_lt (f b) hu').le).trans hd
  obtain ⟨a, t, hat, ht⟩ := lift_initial_form i x y z f hm hz hfz hfi hg
  obtain ⟨w, hw⟩ := hf (f b / f u)
  have he : t - (b + -(u * w)) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, map_add, map_neg, map_mul, hw, ht, ← sub_eq_add_neg, sub_eq_zero,
      eq_sub_iff_add_eq]
    exact EuclideanDomain.mod_add_div (f b) (f u)
  rw [hker, Ideal.mem_span_singleton] at he
  obtain ⟨v, hv⟩ := he
  refine ⟨-(u * w), J.neg_mem (J.mul_mem_right w hu), a, v, ?_⟩
  rw [← hv, add_sub_cancel, hat]

omit [IsLocalRing R] in
/-- Lift the approximation through all powers of the exceptional parameter.
On the transformed Artinian quotient a sufficiently high power is zero. -/
theorem approximate_of_power (J : Ideal B) (d : B)
    (ha : ∀ b : B, ∃ c ∈ J, ∃ (a : R) (v : B), i a = d * (b + c + i x * v))
    (hn : ∃ n : ℕ, i x ^ n ∈ J) (b : B) :
    ∃ c ∈ J, ∃ a : R, i a = d * (b + c) := by
  have h (m : ℕ) : ∃ c ∈ J, ∃ (a : R) (v : B), i a = d * (b + c + i x ^ m * v) := by
    induction m with
    | zero => exact ⟨0, J.zero_mem, 0, -b, by simp⟩
    | succ m ih =>
      obtain ⟨c, hc, a, v, he⟩ := ih
      obtain ⟨c', hc', a', v', he'⟩ := ha v
      refine ⟨c - i x ^ m * c', J.sub_mem hc (J.mul_mem_left _ hc'), a - x ^ m * a', -v', ?_⟩
      rw [map_sub, map_mul, map_pow, he, he', pow_succ]
      ring
  obtain ⟨n, hn⟩ := hn
  obtain ⟨c, hc, a, v, he⟩ := h n
  exact ⟨c + i x ^ n * v, J.add_mem hc (J.mul_mem_right _ hn), a, by rw [he, add_assoc]⟩

omit [IsLocalRing R] in
/-- After localizing at a prime of the chart, every class in the transformed
quotient has a representative in the chart up to multiplication by a unit. -/
theorem approximate_at_prime {J : Ideal B} (d : B)
    (h : ∀ b : B, ∃ c ∈ J, ∃ a : R, i a = d * (b + c))
    (P : Ideal B) [P.IsPrime] (S : Type u) [CommRing S] [Algebra B S]
    [IsLocalization.AtPrime S P] (b : S) :
    ∃ t : S, IsUnit t ∧ ∃ c ∈ J.map (algebraMap B S), ∃ a : R,
      algebraMap B S (i a) = algebraMap B S d * (t * b + c) := by
  obtain ⟨⟨w, t⟩, hw⟩ := IsLocalization.surj P.primeCompl b
  obtain ⟨c, hc, a, ha⟩ := h w
  refine ⟨algebraMap B S t, IsLocalization.map_units S t, algebraMap B S c,
    Ideal.mem_map_of_mem _ hc, a, ?_⟩
  rw [ha, map_mul, map_add, ← hw, mul_comm b]

end Approximation

section Transform

variable {R B S V : Type u} [CommRing R] [IsLocalRing R] [CommRing B] [IsDomain B]

omit [IsDomain B] in
private theorem pair_transform (i : R →+* B) (hi : Function.Injective i)
    (x y : R) (z : B) (hm : maximalIdeal R = Ideal.span ({x,y} : Set R))
    (hz : i x * z = i y)
    (f : B →+* (ResidueField R)[X]) (hfz : f z = X) (hfi : ∀ r : R, f (i r) = C (residue R r))
    (a b : R) (r : ℕ) (hle : Ideal.span ({a,b} : Set R) ≤ maximalIdeal R ^ r)
    (hne : ¬ Ideal.span ({a,b} : Set R) ≤ maximalIdeal R ^ (r + 1)) :
    ∃ (a' b' : B), i a = i x ^ r * a' ∧ i b = i x ^ r * b' ∧
      ∃ u ∈ Ideal.span ({a',b'} : Set B), f u ≠ 0 ∧ (f u).natDegree ≤ r := by
  have ha := hle (Ideal.subset_span (by simp : a ∈ ({a,b} : Set R)))
  have hb := hle (Ideal.subset_span (by simp : b ∈ ({a,b} : Set R)))
  by_cases h : a ∈ maximalIdeal R ^ (r + 1)
  · have hb' : b ∉ maximalIdeal R ^ (r + 1) :=
      fun hb' ↦ hne (Ideal.span_le.mpr (Set.pair_subset h hb'))
    obtain ⟨b', eb, hne', hd⟩ := chart_initial_form i x y z f hi hm hz hfz hfi hb hb'
    obtain ⟨p, -, ea⟩ := chart_expansion i x y z hm hz ha
    exact ⟨_, b', ea, eb, b', Ideal.subset_span (by simp), hne', hd⟩
  · obtain ⟨a', ea, hne', hd⟩ := chart_initial_form i x y z f hi hm hz hfz hfi ha h
    obtain ⟨p, -, eb⟩ := chart_expansion i x y z hm hz hb
    exact ⟨a', _, ea, eb, a', Ideal.subset_span (by simp), hne', hd⟩

/-- Under a quadratic transformation the order of the ideal of a pair can be
removed from both entries. The transformed pair has strictly smaller colength.
This gives a terminating process without choosing a resolution in advance. -/
theorem shorter_pair [IsNoetherianRing R] [IsDomain R]
    (i : R →+* B) (hi : Function.Injective i)
    (x y : R) (z : B) (hx : x ∈ maximalIdeal R) (hx0 : x ≠ 0)
    (hm : maximalIdeal R = Ideal.span ({x,y} : Set R)) (hz : i x * z = i y)
    (f : B →+* (ResidueField R)[X]) (hfz : f z = X) (hfi : ∀ r : R, f (i r) = C (residue R r))
    (hf : Function.Surjective f) (hker : RingHom.ker f = Ideal.span {i x})
    (P : Ideal B) [P.IsPrime] (hp : i x ∈ P)
    (S : Type u) [CommRing S] [IsDomain S] [Algebra B S] [IsLocalization.AtPrime S P]
    (a b : R) (hb : b ≠ 0) (ht : Ideal.span ({a,b} : Set R) ≠ ⊤)
    (n : ℕ) (hn : Order.coheight (Ideal.span ({a,b} : Set R)) ≤ n) :
    ∃ (a' b' d : S), algebraMap B S (i a) = d * a' ∧ algebraMap B S (i b) = d * b' ∧
      d ≠ 0 ∧ b' ≠ 0 ∧ Order.coheight (Ideal.span ({a',b'} : Set S)) < n := by
  let I := Ideal.span ({a,b} : Set R)
  have hI : I ≠ ⊥ := fun h ↦ hb (show b ∈ (⊥ : Ideal R) from h ▸
    (show b ∈ I from Ideal.subset_span (by simp)))
  obtain ⟨r, hr, hle, hne⟩ := exists_order I hI ht
  obtain ⟨a', b', ea, eb, u, hu, hfu, hdu⟩ := pair_transform i hi x y z hm hz f hfz hfi a b r hle hne
  let J := Ideal.span ({a',b'} : Set B)
  let d := i x ^ r
  let j := algebraMap B S
  have hiJ : I ≤ (Ideal.span {d} * J).comap i := by
    refine Ideal.span_le.mpr (Set.pair_subset ?_ ?_)
    · exact Ideal.mem_span_singleton_mul.mpr ⟨a', Ideal.subset_span (by simp), ea.symm⟩
    · exact Ideal.mem_span_singleton_mul.mpr ⟨b', Ideal.subset_span (by simp), eb.symm⟩
  obtain ⟨l, hl⟩ := exists_power_le_of_coheight (lt_of_le_of_lt hn (WithTop.coe_lt_top _)).ne
  have hl' : i x ^ l ∈ J := by
    rw [← map_pow]
    obtain ⟨c, hc, he⟩ := Ideal.mem_span_singleton_mul.mp
      (show i (x ^ l) ∈ Ideal.span {d} * J from hiJ (hl (Ideal.pow_mem_pow hx l)))
    exact he ▸ J.mul_mem_left d hc
  have happrox := approximate_of_power i x J d
    (approximate_mod_parameter i x y z f hm hz hfz hfi hf hker J u hu hfu hdu) ⟨l, hl'⟩
  have hj : Function.Injective j := IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors
  have hd : j d ≠ 0 := (map_ne_zero_iff _ hj).mpr (pow_ne_zero _ ((map_ne_zero_iff _ hi).mpr hx0))
  have eb' : j (i b) = j d * j b' := by rw [eb, map_mul]
  have ea' : j (i a) = j d * j a' := by rw [ea, map_mul]
  have hb' : j b' ≠ 0 := fun h ↦ (map_ne_zero_iff (j.comp i) (hj.comp hi)).mpr hb
    (show (j.comp i) b = 0 by rw [RingHom.comp_apply, eb', h, mul_zero])
  refine ⟨j a', j b', j d, ea', eb', hd, hb', ?_⟩
  have heJ : J.map j = Ideal.span ({j a',j b'} : Set S) := by
    simp [J, Ideal.map_span]
  rw [← heJ]
  refine coheight_lt_of_approx (j.comp i) I (J.map j) (j d) hd ?_ ?_
    (approximate_at_prime i d happrox P S) n hn
  · intro h
    have hdp : d ∈ P := P.pow_mem_of_mem hp _ hr
    have hunit := (IsLocalization.AtPrime.isUnit_to_map_iff S P d).mp h
    exact hunit hdp
  · refine Ideal.span_le.mpr (Set.pair_subset ?_ ?_)
    · exact Ideal.mem_span_singleton_mul.mpr
        ⟨j a', Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp)), ea'.symm⟩
    · exact Ideal.mem_span_singleton_mul.mpr
        ⟨j b', Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp)), eb'.symm⟩

end Transform

end SectionConjecture.SectionExtension
