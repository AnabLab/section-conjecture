import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.KummerExtension

/-!
# Extensions of a valuation with residue degree equal to the degree

Step D3.6 of the plan for §3 (#869, #868): the central valuation of a Kummer cover.

Let `A` be a valuation subring of a field `F`, and `L = F(u)` a finite extension with power basis
`1, u, …, u^{n-1}`. Let `P ∈ A[X]` be monic of degree `n` with `P(u) = 0`, whose reduction
`P̄ ∈ κ(A)[X]` is irreducible (`MonogenicValuation.Data`). Then:

* `Data.valuationSubring`: `A[u]` is a valuation subring of `L`;
* `Data.comap_valuationSubring`: it lies over `A`;
* `Data.eq_valuationSubring`: it is the only valuation subring of `L` over `A`;
* `Data.residueEquiv`: its residue field is `κ(A)[X]/(P̄)`, with `u ↦ X`.

The proof is elementary. Every `z ∈ L^×` is `c y` with `c ∈ F` and `y = q(u)`, where
`q ∈ A[X]` has degree `< n` and a coefficient `1` (`Data.exists_normalize`). Then `q̄ ≠ 0` in the
field `κ(A)[X]/(P̄)`, which forces `y⁻¹ ∈ A[u]` (`Data.inv_mem_of_normalized`).

For the Kummer cover `u^{p^N} = f` with `f ∈ A` and `f̄` not a `p`-th power
(`Data.kummer`), this is D3.6: the Gauss valuation `v_Y` has a unique extension to `F_D`, with
residue field `F_0(f̄^{1/p^N})`, purely inseparable of degree `p^N` over `F_0`.

Searched Mathlib, TauCeti and openai/math: Mathlib has the existence of extensions of valuation
subrings (`LocalSubring.exists_le_valuationSubring`), but no uniqueness and no residue field of an
extension.
-/

noncomputable section

open Polynomial IsLocalRing

namespace SectionConjecture.MonogenicValuation

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- **A monogenic extension with irreducible residue polynomial.** `L = F(u)` has the power basis
`pb` with generator `u`, and `P ∈ A[X]` is monic of degree `[L : F]` with `P(u) = 0` and `P̄`
irreducible over `κ(A)`. -/
structure Data (A : ValuationSubring F) (L : Type*) [Field L] [Algebra F L] where
  /-- The power basis `1, u, …, u^{n-1}`. -/
  pb : PowerBasis F L
  /-- The polynomial `P ∈ A[X]`. -/
  P : A[X]
  monic : P.Monic
  aeval_gen : aeval pb.gen (P.map (algebraMap A F)) = 0
  natDegree_eq : P.natDegree = pb.dim
  irreducible : Irreducible (P.map (residue A))

namespace Data

variable {A : ValuationSubring F} (d : Data A L)

/-- `P̄ ∈ κ(A)[X]`. -/
abbrev Pbar : (ResidueField A)[X] := d.P.map (residue A)

/-- Evaluation at the generator: `q ↦ q(u)`. -/
def ev : A[X] →+* L :=
  eval₂RingHom ((algebraMap F L).comp (algebraMap A F)) d.pb.gen

theorem ev_apply (q : A[X]) : d.ev q = aeval d.pb.gen (q.map (algebraMap A F)) := by
  rw [ev, coe_eval₂RingHom, aeval_def, eval₂_map]

theorem ev_C (a : A) : d.ev (C a) = algebraMap F L a := by
  simp [ev]

theorem ev_X : d.ev X = d.pb.gen := by
  simp [ev]

theorem ev_P : d.ev d.P = 0 := by
  rw [ev_apply, d.aeval_gen]

theorem degree_P : d.P.degree = d.pb.dim := by
  rw [degree_eq_natDegree d.monic.ne_zero, d.natDegree_eq]

/-- The kernel of `q ↦ q(u)` is `(P)`. -/
theorem dvd_of_ev_eq_zero {q : A[X]} (hq : d.ev q = 0) : d.P ∣ q := by
  rw [← modByMonic_eq_zero_iff_dvd d.monic]
  by_contra hne
  have hmod : d.ev (q %ₘ d.P) = 0 := by
    have h := modByMonic_add_div q d.P
    rw [← h, map_add, map_mul, d.ev_P, zero_mul, add_zero] at hq
    exact hq
  have h1 : (q %ₘ d.P).map (algebraMap A F) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (IsFractionRing.injective A F)).mpr hne
  have h3 := minpoly.degree_le_of_ne_zero F d.pb.gen h1 (by rwa [← ev_apply])
  rw [d.pb.degree_minpoly, degree_map_eq_of_injective (IsFractionRing.injective A F)] at h3
  have h4 := degree_modByMonic_lt q d.monic
  rw [d.degree_P] at h4
  exact absurd (h3.trans_lt h4) (lt_irrefl _)

/-- `q ↦ q̄ mod P̄`, from `A[X]` to `κ(A)[X]/(P̄)`. -/
def g : A[X] →+* AdjoinRoot d.Pbar :=
  (AdjoinRoot.mk d.Pbar).comp (mapRingHom (residue A))

theorem g_apply (q : A[X]) : d.g q = AdjoinRoot.mk d.Pbar (q.map (residue A)) :=
  rfl

theorem g_C (a : A) : d.g (C a) = AdjoinRoot.of d.Pbar (residue A a) := by
  rw [g_apply, Polynomial.map_C, AdjoinRoot.mk_C]

theorem g_X : d.g X = AdjoinRoot.root d.Pbar := by
  rw [g_apply, Polynomial.map_X, AdjoinRoot.mk_X]

theorem g_P : d.g d.P = 0 :=
  AdjoinRoot.mk_self

theorem g_eq_of_ev_eq {q₁ q₂ : A[X]} (h : d.ev q₁ = d.ev q₂) : d.g q₁ = d.g q₂ := by
  rw [← sub_eq_zero, ← map_sub] at h ⊢
  obtain ⟨s, hs⟩ := d.dvd_of_ev_eq_zero h
  rw [hs, map_mul, d.g_P, zero_mul]

/-- `q̄ ≠ 0` in `κ(A)[X]/(P̄)` if `deg q < n` and `q` has a coefficient `1`. -/
theorem g_ne_zero {q : A[X]} (hq : q.degree < d.P.degree) {i : ℕ} (hi : q.coeff i = 1) :
    d.g q ≠ 0 := by
  rw [g_apply, Ne, AdjoinRoot.mk_eq_zero]
  refine (d.monic.map _).not_dvd_of_degree_lt ?_ ?_
  · intro h
    have h' := congrArg (coeff · i) h
    simp only [coeff_map, hi, map_one, coeff_zero] at h'
    exact one_ne_zero h'
  · calc (q.map (residue A)).degree ≤ q.degree := degree_map_le
      _ < d.P.degree := hq
      _ = d.Pbar.degree := (d.monic.degree_map _).symm

/-- **Normal form**: every `z ≠ 0` is `c q(u)` with `c ∈ F^×` and `q ∈ A[X]` of degree `< n` with
a coefficient `1`. Take `c` the coefficient of `z` in the power basis of largest valuation. -/
theorem exists_normalize {z : L} (hz : z ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ q : A[X], q.degree < d.P.degree ∧ (∃ i, q.coeff i = 1) ∧
      z = algebraMap F L c * d.ev q := by
  set r := d.pb.basis.repr z
  have hsum : z = ∑ i, r i • d.pb.gen ^ (i : ℕ) := by
    conv_lhs => rw [← d.pb.basis.sum_repr z]
    simp [r, d.pb.coe_basis]
  have hz' : ∃ i, r i ≠ 0 := by
    by_contra h
    simp only [ne_eq, not_exists, not_not] at h
    exact hz (by rw [hsum]; simp [h])
  obtain ⟨i₀, hi₀⟩ := hz'
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ A.valuation (r i))
    ⟨i₀, Finset.mem_univ _⟩
  have hrj : r j ≠ 0 := by
    intro h0
    have h := hj i₀ (Finset.mem_univ _)
    rw [h0, map_zero] at h
    exact hi₀ ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hvj : 0 < A.valuation (r j) := (Valuation.pos_iff _).mpr hrj
  have hmem : ∀ i, r i / r j ∈ A := fun i ↦ by
    rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ hvj]
    exact hj i (Finset.mem_univ _)
  let a : Fin d.pb.dim → A := fun i ↦ ⟨r i / r j, hmem i⟩
  refine ⟨r j, hrj, ∑ i, C (a i) * X ^ (i : ℕ), ?_, ⟨j, ?_⟩, ?_⟩
  · rw [d.degree_P]
    exact degree_sum_fin_lt a
  · rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Fin.val_inj]
    rw [Finset.sum_ite_eq Finset.univ j (fun i ↦ a i)]
    simp only [Finset.mem_univ, ↓reduceIte]
    exact Subtype.ext (div_self hrj)
  · rw [map_sum, Finset.mul_sum, hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_pow, ev_C, ev_X, a, Algebra.smul_def]
    rw [← mul_assoc, ← map_mul]
    congr 2
    field_simp

/-- The ring `A[u] ⊆ L`. -/
def R : Subring L :=
  d.ev.range

theorem ev_mem (q : A[X]) : d.ev q ∈ d.R :=
  ⟨q, rfl⟩

theorem residue_eq_zero_of_not_mem {c : F} (hc : c ∉ A) (hc' : c⁻¹ ∈ A) :
    residue A ⟨c⁻¹, hc'⟩ = 0 := by
  rw [residue_eq_zero_iff, A.valuation_lt_one_iff]
  exact A.mem_nonunits_iff.mp (A.inv_mem_nonunits_iff.mpr (Or.inr hc))

/-- If `c ∉ A` and `y q(u) = 1/c`, then `ȳ q̄ = 0`. -/
theorem g_mul_eq_zero {c : F} (hc : c ∉ A) {q₁ q₂ : A[X]}
    (h : d.ev q₁ * d.ev q₂ = algebraMap F L c⁻¹) : d.g q₁ * d.g q₂ = 0 := by
  have hc' : c⁻¹ ∈ A := (A.mem_or_inv_mem c).resolve_left hc
  rw [← map_mul, d.g_eq_of_ev_eq (q₂ := C ⟨c⁻¹, hc'⟩) (by rw [map_mul, h, ev_C]), g_C,
    residue_eq_zero_of_not_mem hc hc', map_zero]

/-- **Normalized elements are units of `A[u]`.** -/
theorem inv_mem_of_normalized {q : A[X]} (hq : q.degree < d.P.degree) {i : ℕ}
    (hi : q.coeff i = 1) : (d.ev q)⁻¹ ∈ d.R := by
  have : Fact (Irreducible d.Pbar) := ⟨d.irreducible⟩
  have hy0 : d.ev q ≠ 0 := by
    intro h
    exact d.g_ne_zero hq hi (by rw [d.g_eq_of_ev_eq (q₂ := 0) (by rw [h, map_zero]), map_zero])
  obtain ⟨c, hc, q', hq', ⟨i', hi'⟩, hinv⟩ := d.exists_normalize (inv_ne_zero hy0)
  by_cases hcA : c ∈ A
  · rw [hinv]
    exact ⟨C ⟨c, hcA⟩ * q', by rw [map_mul, ev_C]⟩
  · exfalso
    have h : d.ev q * d.ev q' = algebraMap F L c⁻¹ := by
      have h1 : d.ev q * (algebraMap F L c * d.ev q') = 1 := by
        rw [← hinv, mul_inv_cancel₀ hy0]
      rw [map_inv₀]
      exact eq_inv_of_mul_eq_one_left (by rw [← h1]; ring)
    exact mul_ne_zero (d.g_ne_zero hq hi) (d.g_ne_zero hq' hi') (d.g_mul_eq_zero hcA h)

theorem mem_or_inv_mem (z : L) : z ∈ d.R ∨ z⁻¹ ∈ d.R := by
  by_cases hz : z = 0
  · left
    rw [hz]
    exact zero_mem _
  obtain ⟨c, -, q, hq, ⟨i, hi⟩, rfl⟩ := d.exists_normalize hz
  rcases A.mem_or_inv_mem c with hcA | hcA
  · left
    exact ⟨C ⟨c, hcA⟩ * q, by rw [map_mul, ev_C]⟩
  · right
    rw [mul_inv, ← map_inv₀]
    exact mul_mem ⟨C ⟨c⁻¹, hcA⟩, by rw [ev_C]⟩ (d.inv_mem_of_normalized hq hi)

/-- **`A[u]` is a valuation subring of `L`.** -/
def valuationSubring : ValuationSubring L where
  toSubring := d.R
  mem_or_inv_mem' := d.mem_or_inv_mem

theorem mem_valuationSubring {z : L} : z ∈ d.valuationSubring ↔ z ∈ d.R :=
  Iff.rfl

/-- **`A[u]` lies over `A`.** If `a ∉ A` had `a ∈ A[u]`, then `a⁻¹ ∈ 𝔪_A` would give
`1 = ā · 0` in `κ(A)[X]/(P̄)`. -/
theorem comap_valuationSubring : d.valuationSubring.comap (algebraMap F L) = A := by
  have : Fact (Irreducible d.Pbar) := ⟨d.irreducible⟩
  ext a
  rw [ValuationSubring.mem_comap, mem_valuationSubring]
  refine ⟨fun ha ↦ ?_, fun ha ↦ ⟨C ⟨a, ha⟩, d.ev_C _⟩⟩
  by_contra haA
  obtain ⟨q, hq⟩ := ha
  have ha' : a⁻¹ ∈ A := (A.mem_or_inv_mem a).resolve_left haA
  have ha0 : a ≠ 0 := fun h ↦ haA (h ▸ zero_mem A)
  have h := d.g_eq_of_ev_eq (q₁ := q * C ⟨a⁻¹, ha'⟩) (q₂ := 1) (by
    rw [map_mul, hq, d.ev_C, map_one]
    change algebraMap F L a * algebraMap F L a⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ ha0, map_one])
  rw [map_mul, g_C, residue_eq_zero_of_not_mem haA ha', map_zero, mul_zero, map_one] at h
  exact zero_ne_one h

/-- **Nonunits of `A[u]` reduce to `0`.** -/
theorem g_eq_zero_of_inv_not_mem {q : A[X]} (hinv : (d.ev q)⁻¹ ∉ d.R) : d.g q = 0 := by
  have : Fact (Irreducible d.Pbar) := ⟨d.irreducible⟩
  by_cases hy0 : d.ev q = 0
  · rw [d.g_eq_of_ev_eq (q₂ := 0) (by rw [hy0, map_zero]), map_zero]
  obtain ⟨c, hc, q', hq', ⟨i', hi'⟩, hc'⟩ := d.exists_normalize (inv_ne_zero hy0)
  have hcA : c ∉ A := fun hcA ↦ hinv (by rw [hc']; exact ⟨C ⟨c, hcA⟩ * q', by rw [map_mul, ev_C]⟩)
  have h : d.ev q * d.ev q' = algebraMap F L c⁻¹ := by
    have h1 : d.ev q * (algebraMap F L c * d.ev q') = 1 := by
      rw [← hc', mul_inv_cancel₀ hy0]
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left (by rw [← h1]; ring)
  exact (mul_eq_zero.mp (d.g_mul_eq_zero hcA h)).resolve_right (d.g_ne_zero hq' hi')

/-- Units of `A[u]` do not reduce to `0`. -/
theorem g_ne_zero_of_inv_mem {q : A[X]} (hy0 : d.ev q ≠ 0) (hinv : (d.ev q)⁻¹ ∈ d.R) :
    d.g q ≠ 0 := by
  have : Fact (Irreducible d.Pbar) := ⟨d.irreducible⟩
  obtain ⟨q', hq'⟩ := hinv
  intro h
  have h1 := d.g_eq_of_ev_eq (q₁ := q * q') (q₂ := 1) (by
    rw [map_mul, hq', mul_inv_cancel₀ hy0, map_one])
  rw [map_mul, h, zero_mul, map_one] at h1
  exact zero_ne_one h1

/-- **`A[u]` is the only valuation subring of `L` over `A`.** A valuation subring `B` over `A`
contains `u` (`u` is integral over `A`), so `A[u] ⊆ B`. If `z ∈ B ∖ A[u]`, then `z⁻¹ = q(u)` is a
nonunit of `A[u]`, so `q̄ = 0` and `v_B(z⁻¹) < 1`, contradicting `v_B(z) ≤ 1`. -/
theorem eq_valuationSubring (B : ValuationSubring L) (hB : B.comap (algebraMap F L) = A) :
    B = d.valuationSubring := by
  have hA : ∀ a : A, algebraMap F L (algebraMap A F a) ∈ B := fun a ↦ by
    have h : (a : F) ∈ B.comap (algebraMap F L) := by rw [hB]; exact a.2
    exact h
  have hAm : ∀ a : A, residue A a = 0 → B.valuation (algebraMap F L (algebraMap A F a)) < 1 := by
    intro a ha
    have ha' := A.mem_nonunits_iff_or.mp
      (A.mem_nonunits_iff.mpr ((A.valuation_lt_one_iff a).mp ((residue_eq_zero_iff a).mp ha)))
    rw [← B.mem_nonunits_iff, B.mem_nonunits_iff_or]
    rcases ha' with ha0 | hinv
    · left
      change algebraMap F L (a : F) = 0
      rw [ha0, map_zero]
    · right
      intro h
      rw [← map_inv₀] at h
      have h' : (a : F)⁻¹ ∈ B.comap (algebraMap F L) := h
      rw [hB] at h'
      exact hinv h'
  have hu : d.pb.gen ∈ B := by
    by_contra hu
    have hv : 1 < B.valuation d.pb.gen :=
      not_le.mp fun h ↦ hu ((B.valuation_le_one_iff _).mp h)
    have h0 := d.ev_P
    rw [d.monic.as_sum, map_add, map_sum] at h0
    simp only [map_mul, map_pow, ev_X] at h0
    have hlt : B.valuation (∑ i ∈ Finset.range d.P.natDegree, d.ev (C (d.P.coeff i)) *
        d.pb.gen ^ i) < B.valuation d.pb.gen ^ d.P.natDegree := by
      refine Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hv)))
        fun i hi ↦ ?_
      rw [map_mul, map_pow]
      calc B.valuation (d.ev (C (d.P.coeff i))) * B.valuation d.pb.gen ^ i
          ≤ B.valuation d.pb.gen ^ i :=
            mul_le_of_le_one_left zero_le ((B.valuation_le_one_iff _).mpr (by
              rw [ev_C]; exact hA _))
        _ < B.valuation d.pb.gen ^ d.P.natDegree :=
            pow_lt_pow_right₀ hv (Finset.mem_range.mp hi)
    have heq := congrArg B.valuation (eq_neg_of_add_eq_zero_left h0)
    rw [map_pow, Valuation.map_neg] at heq
    exact absurd heq (ne_of_gt hlt)
  have hR : ∀ q : A[X], d.ev q ∈ B := fun q ↦ by
    rw [ev, coe_eval₂RingHom, eval₂_eq_sum_range]
    exact sum_mem fun i _ ↦ mul_mem (hA _) (pow_mem hu _)
  ext z
  constructor
  · intro hz
    by_contra hzR
    have hz0 : z ≠ 0 := fun h ↦ hzR (h ▸ zero_mem _)
    obtain ⟨q, hq⟩ := (d.mem_or_inv_mem z).resolve_left hzR
    have hg : d.g q = 0 := d.g_eq_zero_of_inv_not_mem (by rwa [hq, inv_inv])
    have hev : d.ev (q %ₘ d.P) = d.ev q := by
      conv_rhs => rw [← modByMonic_add_div q d.P]
      rw [map_add, map_mul, d.ev_P, zero_mul, add_zero]
    have hg₀ : d.g (q %ₘ d.P) = 0 := (d.g_eq_of_ev_eq hev).trans hg
    have hmap : (q %ₘ d.P).map (residue A) = 0 := by
      by_contra hne
      rw [g_apply, AdjoinRoot.mk_eq_zero] at hg₀
      refine (d.monic.map _).not_dvd_of_degree_lt hne (degree_map_le.trans_lt ?_) hg₀
      rw [d.monic.degree_map]
      exact degree_modByMonic_lt q d.monic
    have hlt : B.valuation (d.ev (q %ₘ d.P)) < 1 := by
      rw [ev, coe_eval₂RingHom, eval₂_eq_sum_range]
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ ↦ ?_
      rw [map_mul, map_pow]
      refine (mul_le_of_le_one_right zero_le
        (pow_le_one₀ zero_le ((B.valuation_le_one_iff _).mpr hu))).trans_lt (hAm _ ?_)
      rw [← coeff_map, hmap, coeff_zero]
    have h1 : B.valuation z * B.valuation z⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
    rw [← hq, ← hev] at h1
    exact absurd h1 (ne_of_lt ((mul_le_of_le_one_left zero_le
      ((B.valuation_le_one_iff _).mpr hz)).trans_lt hlt))
  · rintro ⟨q, rfl⟩
    exact hR q

include d in
/-- **`A` has exactly one extension to `L`.** -/
theorem existsUnique_comap_eq : ∃! B : ValuationSubring L, B.comap (algebraMap F L) = A :=
  ⟨d.valuationSubring, d.comap_valuationSubring, d.eq_valuationSubring⟩

/-! ### The residue field -/

/-- `q ↦ q(u)`, from `A[X]` onto `A[u]`. -/
def evV : A[X] →+* d.valuationSubring :=
  d.ev.codRestrict d.valuationSubring fun q ↦ d.ev_mem q

theorem coe_evV (q : A[X]) : (d.evV q : L) = d.ev q :=
  rfl

theorem evV_surjective : Function.Surjective d.evV := fun z ↦
  let ⟨q, hq⟩ := z.2
  ⟨q, Subtype.ext hq⟩

/-- The reduction `A[u] → κ(A)[X]/(P̄)`, `q(u) ↦ q̄ mod P̄`. -/
def red : d.valuationSubring →+* AdjoinRoot d.Pbar :=
  d.evV.liftOfSurjective d.evV_surjective ⟨d.g, fun q hq ↦ by
    rw [RingHom.mem_ker] at hq ⊢
    rw [d.g_eq_of_ev_eq (q₂ := 0) (by rw [← coe_evV, hq, map_zero]; rfl), map_zero]⟩

theorem red_evV (q : A[X]) : d.red (d.evV q) = d.g q :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ q

theorem red_surjective : Function.Surjective d.red := by
  intro y
  obtain ⟨r, rfl⟩ := AdjoinRoot.mk_surjective y
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective (residue A) residue_surjective r
  exact ⟨d.evV q, d.red_evV q⟩

/-- **The maximal ideal of `A[u]`** is the kernel of the reduction. -/
theorem ker_red : RingHom.ker d.red = maximalIdeal d.valuationSubring := by
  ext z
  obtain ⟨q, rfl⟩ := d.evV_surjective z
  rw [RingHom.mem_ker, red_evV, ValuationSubring.valuation_lt_one_iff,
    ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, coe_evV]
  constructor
  · intro hg
    by_cases h0 : d.ev q = 0
    · exact Or.inl h0
    · exact Or.inr fun hinv ↦ d.g_ne_zero_of_inv_mem h0 hinv hg
  · rintro (h0 | hinv)
    · rw [d.g_eq_of_ev_eq (q₂ := 0) (by rw [h0, map_zero]), map_zero]
    · exact d.g_eq_zero_of_inv_not_mem hinv

/-- **The residue field of `A[u]` is `κ(A)[X]/(P̄)`.** -/
def residueEquiv : ResidueField d.valuationSubring ≃+* AdjoinRoot d.Pbar :=
  (Ideal.quotEquivOfEq d.ker_red.symm).trans
    (RingHom.quotientKerEquivOfSurjective d.red_surjective)

theorem residueEquiv_residue (q : A[X]) :
    d.residueEquiv (residue _ (d.evV q)) = d.g q :=
  d.red_evV q

/-- Under `residueEquiv`, the residue of `a ∈ A` is `ā`. -/
theorem residueEquiv_residue_C (a : A) :
    d.residueEquiv (residue _ (d.evV (C a))) = AdjoinRoot.of d.Pbar (residue A a) := by
  rw [residueEquiv_residue, g_C]

/-- Under `residueEquiv`, the residue of `u` is the root `X` of `P̄`. -/
theorem residueEquiv_residue_X :
    d.residueEquiv (residue _ (d.evV X)) = AdjoinRoot.root d.Pbar := by
  rw [residueEquiv_residue, g_X]

/-- **The residue degree is `[L : F]`**: `κ(A)[X]/(P̄)` has degree `deg P̄ = n` over `κ(A)`. -/
theorem finrank_adjoinRoot :
    Module.finrank (ResidueField A) (AdjoinRoot d.Pbar) = d.pb.dim := by
  rw [(AdjoinRoot.powerBasis d.irreducible.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
    d.monic.natDegree_map, d.natDegree_eq]

end Data

/-! ### The Kummer case -/

/-- **The Kummer cover `u^{p^N} = f`** (draft §3 l.112–121): `f ∈ A` with `f̄` not a `p`-th power,
for `p` an odd prime, and `L = F(u)` of degree `p^N`. Then `X^{p^N} − f̄` is irreducible over
`κ(A)`, so `A` has the unique extension `A[u]`, with residue field `κ(A)(f̄^{1/p^N})`. When
`κ(A)` has characteristic `p`, that is purely inseparable of degree `p^N` over `κ(A)`. -/
def Data.kummer {A : ValuationSubring F} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : ℕ) (f : A)
    (hf : ∀ b : ResidueField A, b ^ p ≠ residue A f) (pb : PowerBasis F L)
    (hu : pb.gen ^ (p ^ N) = algebraMap F L f) (hdim : pb.dim = p ^ N) : Data A L where
  pb := pb
  P := X ^ (p ^ N) - C f
  monic := monic_X_pow_sub_C f (pow_ne_zero _ hp.ne_zero)
  aeval_gen := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_sub, map_pow, aeval_X,
      aeval_C, hu]
    exact sub_self _
  natDegree_eq := by rw [natDegree_X_pow_sub_C, hdim]
  irreducible := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact X_pow_sub_C_irreducible_of_prime_pow_of_ne_two hp hp2 N hf

end SectionConjecture.MonogenicValuation
