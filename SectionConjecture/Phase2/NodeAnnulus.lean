import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import SectionConjecture.Phase2.DecompositionDensity
import SectionConjecture.Phase2.SpectralCollar
import SectionConjecture.Phase2.TypeTwoPoints
import SectionConjecture.Standard.GaussValuation

/-!
# Laurent approximation on a node annulus of a cyclic cover

Let `C` be an algebraically closed field with a rank-one valuation, `t` a coordinate of the
line over `C` and `z ^ ℓ = t (t - 1) / (t - α)` with `|α| < 1`, as in §5 of *The p-adic section
conjecture* (6 October 2026), proof of `prop:arbitrary-roots`. The inverse image of the annulus
`|α| < |t| < 1` in this cyclic cover is a disjoint union of `ℓ` annuli, one for each root
`η` of `η ^ ℓ = -1`, on which `|z - η| < 1`. We work with the rank-one points of these
annuli, as valuation subrings of an algebraic closure `L` of `C(t)`.

A function `G` of the cyclic cover bounded on such an annulus is a uniform limit of Laurent
polynomials in `t` on each closed subannulus. If `|G| = 1` on the open annulus, then
`G = c (1 + t P(t) + (α/t) R(α/t))` up to an arbitrarily small error, with both tails bounded by
one: this is the estimate of Laurent coefficients in lines 150–167 of the preprint
(`lem:annular-unit` and the limit at the two ends of the annulus).

This file supplies the calculus of uniform Laurent approximation, including geometric series
and roots of principal units of order invertible in the residue field.
-/

namespace SectionConjecture.Phase2

open Polynomial
open scoped IntermediateField Pointwise

namespace NodeAnnulus

variable {C L : Type*} [Field C] [Field L] [Algebra C L]

/-- `V` and `W` have the same valuation subring on the constant field. -/
def SameConst (C : Type*) {L : Type*} [Field C] [Field L] [Algebra C L]
    (W V : ValuationSubring L) : Prop :=
  ∀ c : C, algebraMap C L c ∈ V ↔ algebraMap C L c ∈ W

section Const

variable {W V : ValuationSubring L}

/-- Equal restrictions to the constants give equivalent valuations on the constant field. -/
theorem SameConst.isEquiv (h : SameConst C W V) :
    (V.valuation.comap (algebraMap C L)).IsEquiv (W.valuation.comap (algebraMap C L)) := by
  apply Valuation.isEquiv_of_val_le_one
  intro c
  exact (V.valuation_le_one_iff _).trans ((h c).trans (W.valuation_le_one_iff _).symm)

/-- Powers of a constant of value less than one are uniformly bounded by any nonzero constant
over all valuations with the same restriction to the constants, when that restriction has
rank one. -/
theorem exists_pow_le_const (hr : IsCoatom W) {κ ε : C} (hκ : W.valuation (algebraMap C L κ) < 1)
    (hε : ε ≠ 0) : ∃ n : ℕ, ∀ V : ValuationSubring L, SameConst C W V →
      V.valuation (algebraMap C L κ) ^ n ≤ V.valuation (algebraMap C L ε) := by
  obtain ⟨n, hn⟩ := exists_pow_lt_valuation_of_isCoatom hr hκ
    ((_root_.map_ne_zero (algebraMap C L)).mpr hε)
  refine ⟨n, fun V hV ↦ ?_⟩
  rw [← map_pow, ← map_pow]
  exact (hV.isEquiv.le_iff_le (x := κ ^ n) (y := ε)).mpr (by simpa using hn.le)

/-- One of two constants bounds both. -/
theorem exists_max_const (W : ValuationSubring L) (a b : C) :
    ∃ d : C, (d = a ∨ d = b) ∧ ∀ V : ValuationSubring L, SameConst C W V →
      V.valuation (algebraMap C L a) ≤ V.valuation (algebraMap C L d) ∧
        V.valuation (algebraMap C L b) ≤ V.valuation (algebraMap C L d) := by
  rcases le_total (W.valuation (algebraMap C L a)) (W.valuation (algebraMap C L b)) with h | h
  · exact ⟨b, .inr rfl, fun V hV ↦ ⟨(hV.isEquiv.le_iff_le).mpr h, le_rfl⟩⟩
  · exact ⟨a, .inl rfl, fun V hV ↦ ⟨le_rfl, (hV.isEquiv.le_iff_le).mpr h⟩⟩

/-- One of two constants is bounded by both. -/
theorem exists_min_const (W : ValuationSubring L) (a b : C) :
    ∃ d : C, (d = a ∨ d = b) ∧ ∀ V : ValuationSubring L, SameConst C W V →
      V.valuation (algebraMap C L d) ≤ V.valuation (algebraMap C L a) ∧
        V.valuation (algebraMap C L d) ≤ V.valuation (algebraMap C L b) := by
  rcases le_total (W.valuation (algebraMap C L a)) (W.valuation (algebraMap C L b)) with h | h
  · exact ⟨a, .inl rfl, fun V hV ↦ ⟨le_rfl, (hV.isEquiv.le_iff_le).mpr h⟩⟩
  · exact ⟨b, .inr rfl, fun V hV ↦ ⟨(hV.isEquiv.le_iff_le).mpr h, le_rfl⟩⟩

end Const

section Approx

variable (S : Set (ValuationSubring L)) (t : L)

/-- `h` is a uniform limit on `S` of Laurent polynomials in `t`. -/
def Approx (C : Type*) {L : Type*} [Field C] [Field L] [Algebra C L]
    (S : Set (ValuationSubring L)) (t h : L) : Prop :=
  ∀ ε : C, ε ≠ 0 → ∃ f ∈ Algebra.adjoin C {t, t⁻¹}, ∀ V ∈ S,
    V.valuation (h - f) ≤ V.valuation (algebraMap C L ε)

/-- `h` is bounded on `S` by a constant. -/
def Bdd (C : Type*) {L : Type*} [Field C] [Field L] [Algebra C L]
    (S : Set (ValuationSubring L)) (h : L) : Prop :=
  ∃ B : C, B ≠ 0 ∧ ∀ V ∈ S, V.valuation h ≤ V.valuation (algebraMap C L B)

variable {S t}

/-- A Laurent polynomial is uniformly approximable by Laurent polynomials on any set
of valuations. -/
theorem Approx.of_mem {h : L} (hh : h ∈ Algebra.adjoin C {t, t⁻¹}) : Approx C S t h :=
  fun ε _ ↦ ⟨h, hh, fun V _ ↦ by rw [sub_self, map_zero]; exact zero_le⟩

/-- Every constant is uniformly approximable by Laurent polynomials. -/
theorem Approx.const (c : C) : Approx C S t (algebraMap C L c) :=
  .of_mem (Subalgebra.algebraMap_mem _ c)

/-- The sum of two uniform limits of Laurent polynomials is again such a limit. -/
theorem Approx.add {g h : L} (hg : Approx C S t g) (hh : Approx C S t h) :
    Approx C S t (g + h) := fun ε hε ↦ by
  obtain ⟨a, ha, hav⟩ := hg ε hε
  obtain ⟨b, hb, hbv⟩ := hh ε hε
  refine ⟨a + b, add_mem ha hb, fun V hV ↦ ?_⟩
  rw [add_sub_add_comm]
  exact V.valuation.map_add_le (hav V hV) (hbv V hV)

/-- The sum of two functions bounded by constants is bounded by a constant when all valuations
agree on the constant field. -/
theorem Bdd.add {W : ValuationSubring L} (hS : ∀ V ∈ S, SameConst C W V) {g h : L}
    (hg : Bdd C S g) (hh : Bdd C S h) : Bdd C S (g + h) := by
  obtain ⟨a, ha, hav⟩ := hg
  obtain ⟨b, hb, hbv⟩ := hh
  obtain ⟨d, hd, hdv⟩ := exists_max_const W a b
  refine ⟨d, by rcases hd with rfl | rfl <;> assumption, fun V hV ↦ ?_⟩
  exact V.valuation.map_add_le ((hav V hV).trans (hdv V (hS V hV)).1)
    ((hbv V hV).trans (hdv V (hS V hV)).2)

/-- The product of two functions bounded by constants is bounded by their product. -/
theorem Bdd.mul {g h : L} (hg : Bdd C S g) (hh : Bdd C S h) : Bdd C S (g * h) := by
  obtain ⟨a, ha, hav⟩ := hg
  obtain ⟨b, hb, hbv⟩ := hh
  refine ⟨a * b, mul_ne_zero ha hb, fun V hV ↦ ?_⟩
  rw [map_mul, map_mul, map_mul]
  exact mul_le_mul' (hav V hV) (hbv V hV)

/-- Every constant is bounded by a nonzero constant on any set of valuations. -/
theorem Bdd.const (c : C) : Bdd C S (algebraMap C L c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨1, one_ne_zero, fun V _ ↦ by rw [map_zero, map_zero]; exact zero_le⟩
  · exact ⟨c, hc, fun V _ ↦ le_rfl⟩

/-- The product of two bounded uniform limits of Laurent polynomials is again such a limit,
when all valuations agree on the constants. -/
theorem Approx.mul {W : ValuationSubring L} (hS : ∀ V ∈ S, SameConst C W V) {g h : L}
    (hg : Approx C S t g) (hh : Approx C S t h) (bg : Bdd C S g) (bh : Bdd C S h) :
    Approx C S t (g * h) := fun ε hε ↦ by
  obtain ⟨A, hA, hAv⟩ := bg
  obtain ⟨B, hB, hBv⟩ := bh
  obtain ⟨b, hb, hbv⟩ := hh (ε / A) (div_ne_zero hε hA)
  obtain ⟨M, hM, hMv⟩ := exists_max_const W B (ε / A)
  have hM0 : M ≠ 0 := by rcases hM with rfl | rfl <;> [exact hB; exact div_ne_zero hε hA]
  obtain ⟨a, ha, hav⟩ := hg (ε / M) (div_ne_zero hε hM0)
  refine ⟨a * b, mul_mem ha hb, fun V hV ↦ ?_⟩
  have h1 : g * h - a * b = g * (h - b) + (g - a) * b := by ring
  have hbM : V.valuation b ≤ V.valuation (algebraMap C L M) := by
    have : b = h - (h - b) := by ring
    rw [this]
    exact V.valuation.map_sub_le ((hBv V hV).trans (hMv V (hS V hV)).1)
      ((hbv V hV).trans (hMv V (hS V hV)).2)
  rw [h1]
  refine V.valuation.map_add_le ?_ ?_
  · rw [map_mul, show algebraMap C L ε = algebraMap C L A *
      algebraMap C L (ε / A) by rw [← map_mul, mul_div_cancel₀ _ hA], map_mul]
    exact mul_le_mul' (hAv V hV) (hbv V hV)
  · rw [map_mul, show algebraMap C L ε = algebraMap C L (ε / M) *
      algebraMap C L M by rw [← map_mul, div_mul_cancel₀ _ hM0], map_mul]
    exact mul_le_mul' (hav V hV) hbM

/-- The negative of a uniform limit of Laurent polynomials is again such a limit. -/
theorem Approx.neg {h : L} (hh : Approx C S t h) : Approx C S t (-h) := fun ε hε ↦ by
  obtain ⟨b, hb, hbv⟩ := hh ε hε
  refine ⟨-b, neg_mem hb, fun V hV ↦ ?_⟩
  rw [← neg_add', ← sub_eq_add_neg, V.valuation.map_neg]
  exact hbv V hV

/-- A uniform limit of functions uniformly approximable by Laurent polynomials is itself
uniformly approximable by Laurent polynomials. -/
theorem Approx.of_limit {h : L} (H : ∀ ε : C, ε ≠ 0 → ∃ g, Approx C S t g ∧
    ∀ V ∈ S, V.valuation (h - g) ≤ V.valuation (algebraMap C L ε)) : Approx C S t h :=
  fun ε hε ↦ by
    obtain ⟨g, hg, hgv⟩ := H ε hε
    obtain ⟨f, hf, hfv⟩ := hg ε hε
    refine ⟨f, hf, fun V hV ↦ ?_⟩
    rw [← sub_add_sub_cancel h g f]
    exact V.valuation.map_add_le (hgv V hV) (hfv V hV)

/-- A function of value at most one everywhere is bounded by the constant one. -/
theorem Bdd.of_le_one {h : L} (H : ∀ V ∈ S, V.valuation h ≤ 1) : Bdd C S h :=
  ⟨1, one_ne_zero, fun V hV ↦ by rw [map_one, map_one]; exact H V hV⟩

/-- The inverse of a principal unit with uniformly small Laurent-approximable error is
Laurent-approximable, by the geometric series; this is used near the nodes in §5,
`prop:arbitrary-roots`, of *The p-adic section conjecture* (6 October 2026). -/
theorem Approx.inv_one_add {W : ValuationSubring L} (hr : IsCoatom W)
    (hS : ∀ V ∈ S, SameConst C W V) {u : L} (hu : Approx C S t u) {κ : C}
    (hκ : W.valuation (algebraMap C L κ) < 1)
    (huκ : ∀ V ∈ S, V.valuation u ≤ V.valuation (algebraMap C L κ)) :
    Approx C S t (1 + u)⁻¹ := by
  have hu1 (V) (hV : V ∈ S) : V.valuation u < 1 :=
    (huκ V hV).trans_lt (((hS V hV).isEquiv.lt_one_iff_lt_one (x := κ)).mpr hκ)
  refine .of_limit fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_le_const hr hκ hε
  have hpow (i : ℕ) : Approx C S t ((-u) ^ i) := by
    induction i with
    | zero => simpa using Approx.const (S := S) (t := t) (1 : C)
    | succ i ih =>
      rw [pow_succ]
      refine ih.mul hS hu.neg (.of_le_one fun V hV ↦ ?_) (.of_le_one fun V hV ↦ ?_)
      · rw [map_pow, V.valuation.map_neg]
        exact pow_le_one₀ zero_le (hu1 V hV).le
      · rw [V.valuation.map_neg]
        exact (hu1 V hV).le
  refine ⟨∑ i ∈ Finset.range n, (-u) ^ i, ?_, fun V hV ↦ ?_⟩
  · refine Finset.sum_induction _ (Approx C S t) (fun _ _ ↦ Approx.add) ?_ fun i _ ↦ hpow i
    simpa using Approx.const (S := S) (t := t) (0 : C)
  · have h1 : V.valuation (1 + u) = 1 := V.valuation.map_one_add_of_lt (hu1 V hV)
    have h0 : 1 + u ≠ 0 := fun h ↦ by simp [h] at h1
    have h2 : (1 + u)⁻¹ - ∑ i ∈ Finset.range n, (-u) ^ i = (-u) ^ n * (1 + u)⁻¹ := by
      have := geom_sum_mul_neg (-u) n
      rw [sub_neg_eq_add] at this
      rw [eq_mul_inv_iff_mul_eq₀ h0, sub_mul, inv_mul_cancel₀ h0, this]
      ring
    rw [h2, map_mul, map_inv₀, h1, inv_one, mul_one, map_pow, V.valuation.map_neg]
    exact (pow_le_pow_left₀ zero_le (huκ V hV) n).trans (hn V (hS V hV))

/-- The product of two elements congruent to one modulo a valuation bound `κ ≤ 1` satisfies
the same congruence. -/
theorem sub_one_mul_le {V : ValuationSubring L} {x y : L} {κ : V.ValueGroup}
    (hκ : κ ≤ 1) (hx : V.valuation (x - 1) ≤ κ) (hy : V.valuation (y - 1) ≤ κ) :
    V.valuation (x * y - 1) ≤ κ := by
  have hy1 : V.valuation y ≤ 1 := by
    rw [← sub_add_cancel y 1]
    exact V.valuation.map_add_le (hy.trans hκ) (by simp)
  rw [show x * y - 1 = (x - 1) * y + (y - 1) by ring]
  refine V.valuation.map_add_le ?_ hy
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le hy1).trans hx

/-- A power of an element congruent to one modulo a valuation bound at most one satisfies
the same congruence. -/
theorem sub_one_pow_le {V : ValuationSubring L} {x : L} {κ : V.ValueGroup}
    (hκ : κ ≤ 1) (hx : V.valuation (x - 1) ≤ κ) (n : ℕ) :
    V.valuation (x ^ n - 1) ≤ κ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact sub_one_mul_le hκ ih hx

/-- The quotient `(x ^ ℓ - y ^ ℓ) / (x - y)` is congruent to `ℓ` when `x` and `y` are congruent
to one. -/
theorem geom_sum_sub_le {V : ValuationSubring L} {x y : L} {κ : V.ValueGroup} (hκ : κ ≤ 1)
    (hx : V.valuation (x - 1) ≤ κ) (hy : V.valuation (y - 1) ≤ κ) (ℓ : ℕ) :
    V.valuation (∑ i ∈ Finset.range ℓ, x ^ i * y ^ (ℓ - 1 - i) - ℓ) ≤ κ := by
  have : (∑ i ∈ Finset.range ℓ, x ^ i * y ^ (ℓ - 1 - i) - ℓ : L) =
      ∑ i ∈ Finset.range ℓ, (x ^ i * y ^ (ℓ - 1 - i) - 1) := by simp
  rw [this]
  exact V.valuation.map_sum_le fun i _ ↦
    sub_one_mul_le hκ (sub_one_pow_le hκ hx _) (sub_one_pow_le hκ hy _)

/-- A root congruent to one is as close to one as its power is. -/
theorem sub_one_le_of_pow {V : ValuationSubring L} {y : L} {ℓ : ℕ}
    (hℓ : V.valuation (ℓ : L) = 1) (hy : V.valuation (y - 1) < 1) :
    V.valuation (y - 1) = V.valuation (y ^ ℓ - 1) := by
  have h := geom_sum_sub_le (V := V) (x := y) (y := 1) (κ := V.valuation (y - 1)) hy.le le_rfl
    (by simp) ℓ
  have h1 : V.valuation (∑ i ∈ Finset.range ℓ, y ^ i * 1 ^ (ℓ - 1 - i)) = 1 := by
    rw [← hℓ]
    exact V.valuation.map_eq_of_sub_lt (by rw [hℓ]; exact h.trans_lt hy)
  have h2 := (Commute.all y 1).geom_sum₂_mul ℓ
  rw [one_pow] at h2
  rw [← h2, map_mul, h1, one_mul]

/-- **Roots of prime-to-`p` order of a principal unit**: `y ^ ℓ = 1 + w` with `y` congruent to one
is a uniform limit of Laurent polynomials when `w` is. This uses Newton iteration with
constant derivative `ℓ` for the node annuli in §5, `prop:arbitrary-roots`, of
*The p-adic section conjecture* (6 October 2026). -/
theorem Approx.root {W : ValuationSubring L} (hr : IsCoatom W)
    (hS : ∀ V ∈ S, SameConst C W V) {ℓ : ℕ} (hℓ : W.valuation (ℓ : L) = 1) {w y : L}
    (hw : Approx C S t w) (hy : y ^ ℓ = 1 + w) (hy1 : ∀ V ∈ S, V.valuation (y - 1) < 1) {κ : C}
    (hκ : W.valuation (algebraMap C L κ) < 1)
    (hwκ : ∀ V ∈ S, V.valuation w ≤ V.valuation (algebraMap C L κ)) :
    Approx C S t y := by
  have hℓV (V) (hV : V ∈ S) : V.valuation (ℓ : L) = 1 := by
    have := ((hS V hV).isEquiv.eq_one_iff_eq_one (x := (ℓ : C))).mpr (by simpa using hℓ)
    simpa using this
  have hκV (V) (hV : V ∈ S) := ((hS V hV).isEquiv.lt_one_iff_lt_one (x := κ)).mpr hκ
  have hyκ (V) (hV : V ∈ S) : V.valuation (y - 1) ≤ V.valuation (algebraMap C L κ) := by
    rw [sub_one_le_of_pow (hℓV V hV) (hy1 V hV), hy, add_sub_cancel_left]
    exact hwκ V hV
  let q (x : L) : L := x - (ℓ : L)⁻¹ * (x ^ ℓ - (1 + w))
  let s (n : ℕ) : L := q^[n] 1
  have hs (n : ℕ) : s (n + 1) = q (s n) := Function.iterate_succ_apply' _ _ _
  have herr (n : ℕ) (V) (hV : V ∈ S) :
      V.valuation (s n - y) ≤ V.valuation (algebraMap C L κ) ^ (n + 1) := by
    induction n with
    | zero =>
      rw [zero_add, pow_one, V.valuation.map_sub_swap]
      exact hyκ V hV
    | succ n ih =>
      have hn1 : V.valuation (s n - 1) ≤ V.valuation (algebraMap C L κ) := by
        rw [← sub_add_sub_cancel (s n) y 1]
        refine V.valuation.map_add_le (ih.trans ?_) (hyκ V hV)
        exact pow_le_of_le_one zero_le (hκV V hV).le n.succ_ne_zero
      have hℓ0 : (ℓ : L) ≠ 0 := fun h ↦ by simpa [h] using hℓV V hV
      have he : s (n + 1) - y = -((ℓ : L)⁻¹ *
          (∑ i ∈ Finset.range ℓ, s n ^ i * y ^ (ℓ - 1 - i) - ℓ)) * (s n - y) := by
        have h2 := (Commute.all (s n) y).geom_sum₂_mul ℓ
        rw [hs]
        simp only [q]
        rw [← hy, ← h2]
        field_simp
        ring
      rw [he, map_mul, V.valuation.map_neg, map_mul, map_inv₀, hℓV V hV, inv_one, one_mul,
        pow_succ' _ (n + 1)]
      exact mul_le_mul' (geom_sum_sub_le (hκV V hV).le hn1 (hyκ V hV) ℓ) ih
  have hs1 (n : ℕ) (V) (hV : V ∈ S) : V.valuation (s n) ≤ 1 := by
    rw [show s n = (s n - y) + ((y - 1) + 1) by ring]
    refine V.valuation.map_add_le ((herr n V hV).trans (pow_le_one₀ zero_le (hκV V hV).le)) ?_
    exact V.valuation.map_add_le (hy1 V hV).le (by simp)
  have happ (n : ℕ) : Approx C S t (s n) := by
    induction n with
    | zero => simpa [s] using Approx.const (S := S) (t := t) (1 : C)
    | succ n ih =>
      have hpow (i : ℕ) : Approx C S t (s n ^ i) := by
        induction i with
        | zero => simpa using Approx.const (S := S) (t := t) (1 : C)
        | succ i ihi =>
          rw [pow_succ]
          refine ihi.mul hS ih (.of_le_one fun V hV ↦ ?_) (.of_le_one (hs1 n))
          rw [map_pow]
          exact pow_le_one₀ zero_le (hs1 n V hV)
      have h1 : Approx C S t (s n ^ ℓ - (1 + w)) := by
        rw [sub_eq_add_neg]
        exact (hpow ℓ).add (Approx.neg (.add (by
          simpa using Approx.const (S := S) (t := t) (1 : C)) hw))
      rw [hs]
      simp only [q]
      rw [sub_eq_add_neg]
      refine ih.add (Approx.neg (.mul hS ?_ h1 ?_ (.of_le_one fun V hV ↦ ?_)))
      · simpa using Approx.const (S := S) (t := t) ((ℓ : C)⁻¹)
      · simpa using Bdd.const (S := S) ((ℓ : C)⁻¹)
      · refine V.valuation.map_sub_le ?_ (V.valuation.map_add_le (by simp)
          ((hwκ V hV).trans (hκV V hV).le))
        rw [map_pow]
        exact pow_le_one₀ zero_le (hs1 n V hV)
  refine .of_limit fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_pow_le_const hr hκ hε
  refine ⟨s n, happ n, fun V hV ↦ ?_⟩
  rw [V.valuation.map_sub_swap]
  refine (herr n V hV).trans (le_trans ?_ (hn V (hS V hV)))
  exact pow_le_pow_right_of_le_one' (hκV V hV).le n.le_succ

end Approx

end NodeAnnulus

end SectionConjecture.Phase2
