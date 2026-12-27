import SectionConjecture.Standard.NodeMiddleValuation
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-!
# The invariant valuation at a node

Let `A` be a noetherian integrally closed local domain with field of fractions `M`, with prime
ideals `P = (π, y)` and `Q = (π, x)` such that `P + Q` is the maximal ideal and `P ∩ Q = (π)`
(`IsNode`). This is the local ring at a node of a semistable model. The main result
`IsNode.exists_invariant` gives a valuation ring of `M` that dominates `A` and is preserved by all
automorphisms of `M` that preserve `A` and the pair `{P, Q}`.

No completion is needed. Either `x y = π ^ e u` with a unit `u` for some choice of `x` and `y`; then
the valuation with `val x = val y = e / 2 * val π` is characterized in terms of `A`
(`Level.exists_invariant`). Or there are generators with `x y ∈ (π ^ n)` for every `n`; then the
valuation is characterized by its values on the symbolic powers of `P` and `Q`
(`IsNode.exists_dominates_of_infinite`, `IsNode.le_of_infinite`).
-/

noncomputable section

namespace SectionConjecture.NodeMiddle

open IsLocalRing Polynomial

variable {A : Type*} [CommRing A]

section Symbolic

/-- The contraction of `(π ^ n) A_P` to `A`: an element belongs if a multiplier outside `P`
makes it divisible by `π ^ n`. This uses powers of `(π)`, rather than powers of `P`. -/
def symb (π : A) (P : Ideal A) [hP : P.IsPrime] (n : ℕ) : Ideal A where
  carrier := {f | ∃ s ∉ P, π ^ n ∣ s * f}
  zero_mem' := ⟨1, hP.one_notMem, by simp⟩
  add_mem' := by
    rintro f g ⟨s, hs, a, ha⟩ ⟨t, ht, b, hb⟩
    exact ⟨s * t, hP.mul_notMem hs ht, t * a + s * b, by linear_combination t * ha + s * hb⟩
  smul_mem' := by
    rintro c f ⟨s, hs, a, ha⟩
    exact ⟨s, hs, c * a, by rw [smul_eq_mul]; linear_combination c * ha⟩

/-- Membership in the contraction of `(π ^ n) A_P` means divisibility after multiplication
by an element outside `P`. -/
theorem mem_symb {π : A} {P : Ideal A} [P.IsPrime] {n : ℕ} {f : A} :
    f ∈ symb π P n ↔ ∃ s ∉ P, π ^ n ∣ s * f := Iff.rfl

/-- The power `π ^ n` belongs to the contraction of its principal ideal from `A_P`. -/
theorem pow_mem_symb (π : A) (P : Ideal A) [hP : P.IsPrime] (n : ℕ) : π ^ n ∈ symb π P n :=
  ⟨1, hP.one_notMem, by simp⟩

/-- `symb` is compatible with automorphisms. -/
theorem map_mem_symb {π : A} {P P' : Ideal A} [P.IsPrime] [P'.IsPrime] (s : A ≃+* A)
    (hP : P'.comap s = P) (hπ : π ∣ s π) {n : ℕ} {f : A} (hf : f ∈ symb π P n) :
    s f ∈ symb π P' n := by
  obtain ⟨t, ht, h⟩ := hf
  refine ⟨s t, fun h' => ht (hP ▸ h'), ?_⟩
  rw [← map_mul]
  refine (pow_dvd_pow_of_dvd hπ n).trans ?_
  rw [← map_pow]
  exact map_dvd s h

variable [IsDomain A]

/-- If `P = (π, y)` and `x y ∈ (π ^ n)` with `x ∉ P`, then `(π ^ n, y)` contains the symbolic power
of `P`. -/
theorem exists_of_mem_symb {π : A} (hπ : π ≠ 0) {P : Ideal A} [hP : P.IsPrime] {x y c : A}
    (hPy : P = Ideal.span {π, y}) (hx : x ∉ P) {n : ℕ} (hxy : x * y = π ^ n * c) {f : A}
    (hf : f ∈ symb π P n) : ∃ a b, f = a * π ^ n + b * y := by
  have key : ∀ k ≤ n, ∃ a b, f = a * π ^ k + b * y := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨f, 0, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨a, b, hab⟩ := ih (by omega)
      obtain ⟨s, hs, d, hd⟩ := hf
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_succ_le hk)
      have h1 : π ^ k * (s * x * a) = π ^ k * (π * (π ^ j * (d * x - s * b * c))) := by
        rw [hab] at hd
        linear_combination x * hd - s * b * hxy
      have h2 := mul_left_cancel₀ (pow_ne_zero k hπ) h1
      have hπP : π ∈ P := hPy ▸ Ideal.subset_span (by simp)
      have ha : a ∈ P := (hP.mem_or_mem (h2 ▸ P.mul_mem_right _ hπP)).resolve_left
        (hP.mul_notMem hs hx)
      rw [hPy] at ha
      obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.mp ha
      exact ⟨u, w * π ^ k + b, by rw [hab, ← huw]; ring⟩
  exact key n le_rfl

end Symbolic

section Node

/-- **The setting.** A nonzero parameter `π` in a local ring has incomparable branch primes
`P = (π, y)` and `Q = (π, x)`, with sum the maximal ideal and intersection `(π)`.
Thus the special fibre has two branches meeting at the closed point. -/
structure IsNode [IsLocalRing A] (π : A) (P Q : Ideal A) : Prop where
  ne_zero : π ≠ 0
  prime_left : P.IsPrime
  prime_right : Q.IsPrime
  left : ∃ y, P = Ideal.span {π, y}
  right : ∃ x, Q = Ideal.span {π, x}
  sup : P ⊔ Q = maximalIdeal A
  inf : P ⊓ Q = Ideal.span {π}
  not_le : ¬ P ≤ Q
  not_ge : ¬ Q ≤ P

/-- Branch generators satisfying `P = (π, y)`, `Q = (π, x)` and `x y = π ^ n c`.
The exponent `n` records divisibility of their product by the parameter of the special fibre. -/
def Level (π : A) (P Q : Ideal A) (n : ℕ) (x y c : A) : Prop :=
  P = Ideal.span {π, y} ∧ Q = Ideal.span {π, x} ∧ x * y = π ^ n * c

variable [IsLocalRing A] {π : A} {P Q : Ideal A}

/-- The local node conditions are symmetric in its two branch primes. -/
theorem IsNode.symm (h : IsNode π P Q) : IsNode π Q P where
  ne_zero := h.ne_zero
  prime_left := h.prime_right
  prime_right := h.prime_left
  left := h.right
  right := h.left
  sup := sup_comm P Q ▸ h.sup
  inf := inf_comm P Q ▸ h.inf
  not_le := h.not_ge
  not_ge := h.not_le

omit [IsLocalRing A] in
/-- Interchanging the branch primes and their generators preserves the level equation. -/
theorem Level.symm {n : ℕ} {x y c : A} (h : Level π P Q n x y c) : Level π Q P n y x c :=
  ⟨h.2.1, h.1, by rw [mul_comm, h.2.2]⟩

/-- The parameter of the special fibre belongs to the left branch prime. -/
theorem IsNode.mem_left (h : IsNode π P Q) : π ∈ P := by
  obtain ⟨y, hy⟩ := h.left
  exact hy ▸ Ideal.subset_span (by simp)

/-- The parameter of the special fibre belongs to the right branch prime. -/
theorem IsNode.mem_right (h : IsNode π P Q) : π ∈ Q := h.symm.mem_left

/-- A generator of the right branch modulo `π` does not belong to the left branch prime. -/
theorem Level.x_notMem (hN : IsNode π P Q) {n : ℕ} {x y c : A} (h : Level π P Q n x y c) :
    x ∉ P := by
  intro hx
  refine hN.not_ge ?_
  rw [h.2.1, Ideal.span_le]
  rintro _ (rfl | rfl)
  exacts [hN.mem_left, hx]

/-- A generator of the left branch modulo `π` does not belong to the right branch prime. -/
theorem Level.y_notMem (hN : IsNode π P Q) {n : ℕ} {x y c : A} (h : Level π P Q n x y c) :
    y ∉ Q := h.symm.x_notMem hN.symm

omit [IsLocalRing A] in
/-- The chosen generator of the left branch modulo `π` belongs to that branch prime. -/
theorem Level.y_mem {n : ℕ} {x y c : A} (h : Level π P Q n x y c) : y ∈ P :=
  h.1 ▸ Ideal.subset_span (by simp)

/-- Every element of the maximal ideal is a linear combination of `π` and the two branch
generators. -/
theorem IsNode.exists_of_mem (hN : IsNode π P Q) {n : ℕ} {x y c a : A} (h : Level π P Q n x y c)
    (ha : a ∈ maximalIdeal A) : ∃ α β γ, a = α * π + β * x + γ * y := by
  rw [← hN.sup, h.1, h.2.1] at ha
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hp
  obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hq
  exact ⟨a + c, d, b, by ring⟩

/-- The generators exist at level `1`. -/
theorem IsNode.exists_level_one (hN : IsNode π P Q) : ∃ x y c, Level π P Q 1 x y c := by
  obtain ⟨y, hy⟩ := hN.left
  obtain ⟨x, hx⟩ := hN.right
  have h1 : x * y ∈ P ⊓ Q := ⟨P.mul_mem_left _ (hy ▸ Ideal.subset_span (by simp)),
    Q.mul_mem_right _ (hx ▸ Ideal.subset_span (by simp))⟩
  rw [hN.inf] at h1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1
  exact ⟨x, y, c, hy, hx, by rw [hc, pow_one]⟩

/-- **Improving the generators.** If `x y = π ^ n c` with a nonunit `c = α π + β x + γ y`, then
`(x - π ^ n γ) (y - π ^ n β)` is divisible by `π ^ (n + 1)`. -/
theorem Level.succ (hN : IsNode π P Q) {n : ℕ} (hn : n ≠ 0) {x y c : A}
    (h : Level π P Q n x y c) (hc : c ∈ maximalIdeal A) :
    ∃ x' y' c', Level π P Q (n + 1) x' y' c' := by
  obtain ⟨α, β, γ, habc⟩ := hN.exists_of_mem h hc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  have hspan (z d : A) : Ideal.span {π, z} = Ideal.span {π, z - π ^ (k + 1) * d} := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mem_span_pair.mpr ⟨π ^ k * d, 1, by ring⟩
    · rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.mem_span_pair.mpr ⟨-(π ^ k * d), 1, by ring⟩
  refine ⟨x - π ^ (k + 1) * γ, y - π ^ (k + 1) * β, α + π ^ k * β * γ, ?_, ?_, ?_⟩
  · rw [h.1, hspan]
  · rw [h.2.1, hspan]
  · rw [habc] at h
    linear_combination h.2.2

/-- Either the generators can be chosen with `x y` a unit times `π ^ e` for some `e ≥ 1`, or with
`x y` divisible by any power of `π`. -/
theorem IsNode.finite_or_infinite (hN : IsNode π P Q) :
    (∃ e ≠ 0, ∃ x y u, Level π P Q e x y u ∧ IsUnit u) ∨ ∀ n, ∃ x y c, Level π P Q n x y c := by
  by_contra! hcon
  obtain ⟨h1, n, h2⟩ := hcon
  have key (k : ℕ) : ∃ x y c, Level π P Q (k + 1) x y c := by
    induction k with
    | zero => exact hN.exists_level_one
    | succ k ih =>
      obtain ⟨x, y, c, h⟩ := ih
      exact h.succ hN (by omega) (h1 _ (by omega) x y c h)
  rcases n with _ | k
  · obtain ⟨x, y, c, h⟩ := key 0
    exact h2 x y (π * c) ⟨h.1, h.2.1, by rw [h.2.2]; ring⟩
  · obtain ⟨x, y, c, h⟩ := key k
    exact h2 x y c h

/-- A uniformizer is preserved, up to a unit, by an automorphism that permutes `P` and `Q`. -/
theorem IsNode.exists_unit [IsDomain A] (hN : IsNode π P Q) (s : A ≃+* A)
    (hs : (P.comap s = P ∧ Q.comap s = Q) ∨ (P.comap s = Q ∧ Q.comap s = P)) :
    ∃ u, IsUnit u ∧ s π = π * u := by
  have h1 : (Ideal.span {π}).comap s = Ideal.span {π} := by
    rw [← hN.inf, Ideal.comap_inf]
    rcases hs with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h, h']
    · rw [h, h', inf_comm]
  have h2 : π ∣ s π := by
    rw [← Ideal.mem_span_singleton]
    have : π ∈ (Ideal.span {π}).comap s := h1.ge (Ideal.mem_span_singleton_self π)
    exact this
  have h3 : s π ∣ π := by
    have : s.symm π ∈ Ideal.span {π} := by
      rw [← h1, Ideal.mem_comap]
      exact (congrArg (· ∈ Ideal.span {π}) (s.apply_symm_apply π)).mpr
        (Ideal.mem_span_singleton_self π)
    have := map_dvd s (Ideal.mem_span_singleton.mp this)
    rwa [s.apply_symm_apply] at this
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd h2 h3
  exact ⟨u, u.isUnit, hu.symm⟩

end Node

section Comap

variable {M : Type*} [IsLocalRing A] [Field M] [Algebra A M] {R : ValuationSubring M}
  {σ : M ≃+* M} {s : A ≃+* A}

/-- An element has value at most one for a pulled-back valuation ring exactly when its image
has value at most one. -/
theorem valuation_comap_le_one_iff {z : M} :
    (R.comap (σ : M →+* M)).valuation z ≤ 1 ↔ R.valuation (σ z) ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff]
  rfl

/-- An element is a nonunit of a pulled-back valuation ring exactly when its image is a
nonunit of the original valuation ring. -/
theorem valuation_comap_lt_one_iff {z : M} :
    (R.comap (σ : M →+* M)).valuation z < 1 ↔ R.valuation (σ z) < 1 := by
  have h : (R.comap (σ : M →+* M)).valuation.IsEquiv
      (R.valuation.comap (σ : M →+* M)) :=
    Valuation.isEquiv_iff_val_le_one.mpr fun {x} => valuation_comap_le_one_iff
  exact Valuation.isEquiv_iff_val_lt_one.mp h

/-- An element has value one for a pulled-back valuation ring exactly when its image has
value one. -/
theorem valuation_comap_eq_one_iff {z : M} :
    (R.comap (σ : M →+* M)).valuation z = 1 ↔ R.valuation (σ z) = 1 := by
  apply Valuation.IsEquiv.eq_one_iff_eq_one (v₂ := R.valuation.comap (σ : M →+* M))
  exact Valuation.isEquiv_iff_val_le_one.mpr fun {x} => valuation_comap_le_one_iff

/-- Pulling back a dominating valuation ring along an automorphism preserving `A` still
gives a valuation ring dominating `A`. -/
theorem Dominates.comap (h : Dominates A R)
    (hs : ∀ a, σ (algebraMap A M a) = algebraMap A M (s a)) :
    Dominates A (R.comap (σ : M →+* M)) := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [valuation_comap_le_one_iff, hs]
    exact h.1 _
  · rw [valuation_comap_lt_one_iff, hs]
    exact h.2 _ ((map_mem_nonunits_iff s a).mpr ha)

/-- Residual transcendence of the image of `t` becomes residual transcendence of `t` in the
pulled-back valuation ring when the automorphism preserves `A`. -/
theorem ResidueTranscendental.comap {t : M} (h : ResidueTranscendental A R (σ t))
    (hs : ∀ a, σ (algebraMap A M a) = algebraMap A M (s a)) :
    ResidueTranscendental A (R.comap (σ : M →+* M)) t := by
  rintro p ⟨i, hi⟩
  rw [valuation_comap_eq_one_iff]
  have h1 := h (p.map (s : A →+* A)) ⟨i, by
    rw [coeff_map]
    exact fun h => hi ((map_mem_nonunits_iff s _).mp h)⟩
  convert h1 using 2
  rw [aeval_def, aeval_def, eval₂_map]
  change (σ : M →+* M) _ = _
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext hs

end Comap

section Finite

variable {M : Type*} [IsDomain A] [IsLocalRing A] [Field M] [Algebra A M] [IsFractionRing A M]
  {π : A} {P Q : Ideal A}

/-- Let `x y = π ^ e u` with a unit `u`. An automorphism of `A` that permutes `P` and `Q` maps `x`
and `y` to themselves or to each other, up to units. -/
theorem Level.exists_units (hN : IsNode π P Q) {e : ℕ} {x y u : A} (h : Level π P Q e x y u)
    (hu : IsUnit u) (s : A ≃+* A)
    (hs : (P.comap s = P ∧ Q.comap s = Q) ∨ (P.comap s = Q ∧ Q.comap s = P)) :
    ∃ a b, IsUnit a ∧ IsUnit b ∧ ((s x = a * x ∧ s y = b * y) ∨ (s x = a * y ∧ s y = b * x)) := by
  obtain ⟨w, hw, hsπ⟩ := hN.exists_unit s hs
  have := hN.prime_left
  have := hN.prime_right
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  have hsxy : s x * s y = π ^ e * (w ^ e * s u) := by
    rw [← map_mul, h.2.2, map_mul, map_pow, hsπ]
    ring
  have hx0 : x ≠ 0 := fun h0 => h.x_notMem hN (h0 ▸ P.zero_mem)
  have hy0 : y ≠ 0 := fun h0 => h.y_notMem hN (h0 ▸ Q.zero_mem)
  -- the product of the two factors is a unit
  have key {a b : A} (hab : s x * s y = a * b * (x * y)) : IsUnit a ∧ IsUnit b := by
    have h1 : (a * b * u) * π ^ e = (w ^ e * s u) * π ^ e := by
      rw [hsxy, h.2.2] at hab
      linear_combination -hab
    have h2 := mul_right_cancel₀ (pow_ne_zero e hN.ne_zero) h1
    have h3 : IsUnit (a * b * u) := h2 ▸ (hw.pow e).mul (hu.map s)
    exact isUnit_of_mul_isUnit_left h3 |> fun h => ⟨isUnit_of_mul_isUnit_left h,
      isUnit_of_mul_isUnit_right h⟩
  -- an element of the symbolic power is divisible by `y`
  have hdvd {P' Q' : Ideal A} (hN' : IsNode π P' Q') {x' y' : A} (h' : Level π P' Q' e x' y' u)
      {f g : A} (hf : f ∉ P') (hfg : f * g = π ^ e * (w ^ e * s u)) : ∃ b, g = b * y' := by
    have := hN'.prime_left
    obtain ⟨a, b, hab⟩ := exists_of_mem_symb hN'.ne_zero h'.1 (h'.x_notMem hN') h'.2.2
      (f := g) ⟨f, hf, _, hfg⟩
    refine ⟨a * u' * x' + b, ?_⟩
    rw [hab]
    linear_combination (-a * π ^ e) * hu' - a * u' * h'.2.2
  have hsyx : s y * s x = π ^ e * (w ^ e * s u) := by rw [mul_comm, hsxy]
  rcases hs with ⟨hP, hQ⟩ | ⟨hP, hQ⟩
  · obtain ⟨b, hb⟩ := hdvd hN h (fun h' => h.x_notMem hN (hP ▸ h')) hsxy
    obtain ⟨a, ha⟩ := hdvd hN.symm h.symm (fun h' => h.y_notMem hN (hQ ▸ h')) hsyx
    obtain ⟨h1, h2⟩ := key (a := a) (b := b) (by rw [ha, hb]; ring)
    exact ⟨a, b, h1, h2, .inl ⟨ha, hb⟩⟩
  · obtain ⟨b, hb⟩ := hdvd hN.symm h.symm (fun h' => h.x_notMem hN (hQ ▸ h')) hsxy
    obtain ⟨a, ha⟩ := hdvd hN h (fun h' => h.y_notMem hN (hP ▸ h')) hsyx
    obtain ⟨h1, h2⟩ := key (a := a) (b := b) (by rw [ha, hb]; ring)
    exact ⟨a, b, h1, h2, .inr ⟨ha, hb⟩⟩

omit [IsDomain A] [IsFractionRing A M] in
/-- If `t` is mapped to a unit times `t` or `1 / t`, then the valuation ring determined by `t` is
preserved. -/
private theorem residueTranscendental_apply {R : ValuationSubring M} {t : M}
    (ht : ResidueTranscendental A R t) {z : M} {c : A} (hc : IsUnit c)
    (hz : z = algebraMap A M c * t ∨ z = algebraMap A M c * t⁻¹) :
    ResidueTranscendental A R z := by
  rcases hz with rfl | rfl
  exacts [ht.unit_mul hc, ht.inv.unit_mul hc]

/-- **The middle valuation, for a node of finite thickness.** Let `x y = π ^ e u` with `e ≥ 1` and
a unit `u`. There is a valuation ring that dominates `A` and is preserved by all automorphisms that
preserve `A` and the pair `{P, Q}`. If `e = 2 c`, it is the only one that dominates `A` and in which
`x / π ^ c` is a unit with transcendental residue; if `e = 2 c + 1`, the same holds with `x / y`.

This is the finite-thickness local construction for the fixed-node case of Pop–Stix,
arXiv:1111.1354v1, §5.2, whose geometric lifting argument uses Lemmas 32 and 33. -/
theorem Level.exists_invariant [IsNoetherianRing A] [IsIntegrallyClosed A] (hN : IsNode π P Q)
    {e : ℕ} (he : e ≠ 0) {x y u : A} (h : Level π P Q e x y u) (hu : IsUnit u) :
    ∃ R : ValuationSubring M, Dominates A R ∧ ∀ (σ : M ≃+* M) (s : A ≃+* A),
      (∀ a, σ (algebraMap A M a) = algebraMap A M (s a)) →
      ((P.comap s = P ∧ Q.comap s = Q) ∨ (P.comap s = Q ∧ Q.comap s = P)) →
      R.comap (σ : M →+* M) = R := by
  let i := algebraMap A M
  have hi : Function.Injective i := IsFractionRing.injective A M
  have hx := h.x_notMem hN
  have hy := h.y_notMem hN
  have hx0 : i x ≠ 0 := (map_ne_zero_iff i hi).mpr fun h0 => hx (h0 ▸ P.zero_mem)
  have hy0 : i y ≠ 0 := (map_ne_zero_iff i hi).mpr fun h0 => hy (h0 ▸ Q.zero_mem)
  have hπ0 : i π ≠ 0 := (map_ne_zero_iff i hi).mpr hN.ne_zero
  have hu0 : i u ≠ 0 := (hu.map i).ne_zero
  obtain ⟨u', hu'⟩ := hu.exists_right_inv
  have hu'' : i u * i u' = 1 := by rw [← map_mul, hu', map_one]
  have hxy : i x * i y = i π ^ e * i u := by rw [← map_mul, h.2.2, map_mul, map_pow]
  have hπm : π ∈ maximalIdeal A := hN.sup ▸ Ideal.mem_sup_left hN.mem_left
  have := hN.prime_left
  have := hN.prime_right
  rcases Nat.even_or_odd' e with ⟨c, rfl | rfl⟩
  · -- even thickness
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := c) (by omega)
    let t : M := i x / i π ^ (k + 1)
    have ht0 : t ≠ 0 := div_ne_zero hx0 (pow_ne_zero _ hπ0)
    have hxt : i x = i π * (i π ^ k * t) := by
      simp only [t]
      field_simp
      ring
    have hyt : i y = i π * (i π ^ k * i u * t⁻¹) := by
      have : i y = i π ^ (2 * (k + 1)) * i u / i x := by rw [eq_div_iff hx0, mul_comm, hxy]
      rw [this]
      simp only [t]
      field_simp
      ring
    have ht1 : t ∉ i.range := by
      rintro ⟨a, ha⟩
      refine hx ?_
      have : x = π * (π ^ k * a) := hi (by rw [map_mul, map_mul, map_pow, ha]; exact hxt)
      rw [this]
      exact P.mul_mem_right _ hN.mem_left
    have ht2 : t⁻¹ ∉ i.range := by
      rintro ⟨a, ha⟩
      refine hy ?_
      have : y = π * (π ^ k * u * a) := hi (by
        rw [map_mul, map_mul, map_mul, map_pow, ha]; exact hyt)
      rw [this]
      exact Q.mul_mem_right _ hN.mem_right
    obtain ⟨R, hR, hRt⟩ := exists_dominates ht1 ht2
    refine ⟨R, hR, fun σ s hσ hs => ?_⟩
    have hR' := hR.comap hσ
    refine eq_of_residueTranscendental hR' hR (ϖ := i π) (t := t) hπ0 (hR'.2 π hπm) (hR.2 π hπm)
      (.comap ?_ hσ) hRt fun a ha => ?_
    · obtain ⟨a, b, ha, hb, hab⟩ := h.exists_units hN hu s hs
      obtain ⟨w, hw, hsπ⟩ := hN.exists_unit s hs
      obtain ⟨w', hw'⟩ := hw.exists_right_inv
      have hww : i w * i w' = 1 := by rw [← map_mul, hw', map_one]
      have hw0 : i w ≠ 0 := (hw.map i).ne_zero
      have hw1 : i w' = (i w)⁻¹ := (inv_eq_of_mul_eq_one_right hww).symm
      have hwu : IsUnit w' := .of_mul_eq_one w (by rw [mul_comm, hw'])
      have hσt : σ t = i (s x) / i (s π) ^ (k + 1) := by
        simp only [t, map_div₀, map_pow]
        rw [hσ, hσ]
      rcases hab with ⟨hsx, -⟩ | ⟨hsx, -⟩
      · refine residueTranscendental_apply hRt (ha.mul (hwu.pow (k + 1))) (.inl ?_)
        rw [hσt, hsx, hsπ]
        simp only [t, map_mul, map_pow]
        change i a * i x / (i π * i w) ^ (k + 1) = i a * i w' ^ (k + 1) * (i x / i π ^ (k + 1))
        rw [hw1, mul_pow, inv_pow]
        field_simp
      · refine residueTranscendental_apply hRt ((ha.mul (hwu.pow (k + 1))).mul hu) (.inr ?_)
        rw [hσt, hsx, hsπ]
        simp only [map_mul, map_pow]
        change i a * i y / (i π * i w) ^ (k + 1) = i a * i w' ^ (k + 1) * i u * t⁻¹
        rw [hw1, hyt, mul_pow, inv_pow]
        field_simp
        ring
    · let B := Algebra.adjoin A {i π, t, t⁻¹}
      have h1 : i π ∈ B := Algebra.subset_adjoin (by simp)
      have h2 : t ∈ B := Algebra.subset_adjoin (by simp)
      have h3 : t⁻¹ ∈ B := Algebra.subset_adjoin (by simp)
      have h4 (a : A) : i a ∈ B := B.algebraMap_mem a
      obtain ⟨α, β, γ, rfl⟩ := hN.exists_of_mem h ha
      refine ⟨i α + i β * (i π ^ k * t) + i γ * (i π ^ k * i u * t⁻¹), ?_, ?_⟩
      · exact B.add_mem (B.add_mem (h4 _) (B.mul_mem (h4 _) (B.mul_mem (B.pow_mem h1 _) h2)))
          (B.mul_mem (h4 _) (B.mul_mem (B.mul_mem (B.pow_mem h1 _) (h4 _)) h3))
      · change i (α * π + β * x + γ * y) = _
        rw [map_add, map_add, map_mul, map_mul, map_mul, hxt, hyt]
        ring
  · -- odd thickness
    let t : M := i x / i y
    let Y : M := i y / i π ^ c
    have ht0 : t ≠ 0 := div_ne_zero hx0 hy0
    have hY0 : Y ≠ 0 := div_ne_zero hy0 (pow_ne_zero _ hπ0)
    have hyt : i y = i π ^ c * Y := by
      simp only [Y]
      field_simp
    have hxt : i x = i π ^ c * t * Y := by
      simp only [Y, t]
      field_simp
    have hπt : i π = i u' * t * Y * Y := by
      have h1 : i π ^ (2 * c) * (i π * i u) = i π ^ (2 * c) * (t * Y * Y) := by
        rw [hxt, hyt] at hxy
        linear_combination -hxy
      have h2 := mul_left_cancel₀ (pow_ne_zero _ hπ0) h1
      linear_combination i u' * h2 - i π * hu''
    have ht1 : t ∉ i.range := by
      rintro ⟨a, ha⟩
      refine hx ?_
      have : x = a * y := hi (by rw [map_mul, ha, div_mul_cancel₀ _ hy0])
      rw [this]
      exact P.mul_mem_left _ h.y_mem
    have ht2 : t⁻¹ ∉ i.range := by
      rintro ⟨a, ha⟩
      refine hy ?_
      have : y = a * x := hi (by rw [map_mul, ha, inv_div, div_mul_cancel₀ _ hx0])
      rw [this]
      exact Q.mul_mem_left _ h.symm.y_mem
    obtain ⟨R, hR, hRt⟩ := exists_dominates ht1 ht2
    refine ⟨R, hR, fun σ s hσ hs => ?_⟩
    have hR' := hR.comap hσ
    have hYlt {S : ValuationSubring M} (hS : Dominates A S) (hSt : ResidueTranscendental A S t) :
        S.valuation Y < 1 := by
      by_contra hge
      have h1 := hS.2 π hπm
      have h2 : S.valuation (i u') = 1 := Valuation.Integers.one_of_isUnit'
        (.of_mul_eq_one u (by rw [mul_comm, hu'])) hS.1
      change S.valuation (i π) < 1 at h1
      rw [hπt, map_mul, map_mul, map_mul, h2, hSt.eq_one, one_mul, one_mul] at h1
      exact absurd h1 (not_lt.mpr (one_le_mul (not_lt.mp hge) (not_lt.mp hge)))
    have hRt' : ResidueTranscendental A (R.comap (σ : M →+* M)) t := by
      refine .comap ?_ hσ
      obtain ⟨a, b, ha, hb, hab⟩ := h.exists_units hN hu s hs
      obtain ⟨b', hb'⟩ := hb.exists_right_inv
      have hbb : i b * i b' = 1 := by rw [← map_mul, hb', map_one]
      have hb0 : i b ≠ 0 := (hb.map i).ne_zero
      have hb1 : i b' = (i b)⁻¹ := (inv_eq_of_mul_eq_one_right hbb).symm
      have hbu : IsUnit b' := .of_mul_eq_one b (by rw [mul_comm, hb'])
      have hσt : σ t = i (s x) / i (s y) := by
        simp only [t, map_div₀]
        rw [hσ, hσ]
      refine residueTranscendental_apply hRt (ha.mul hbu) ?_
      rcases hab with ⟨hsx, hsy⟩ | ⟨hsx, hsy⟩
      · left
        rw [hσt, hsx, hsy, map_mul, map_mul]
        change _ = i (a * b') * (i x / i y)
        rw [map_mul, hb1]
        field_simp
      · right
        rw [hσt, hsx, hsy, map_mul, map_mul]
        change _ = i (a * b') * (i x / i y)⁻¹
        rw [map_mul, hb1]
        field_simp
    refine eq_of_residueTranscendental hR' hR (ϖ := Y) (t := t) hY0 (hYlt hR' hRt') (hYlt hR hRt)
      hRt' hRt fun a ha => ?_
    let B := Algebra.adjoin A {Y, t, t⁻¹}
    have h1 : Y ∈ B := Algebra.subset_adjoin (by simp)
    have h2 : t ∈ B := Algebra.subset_adjoin (by simp)
    have h4 (a : A) : i a ∈ B := B.algebraMap_mem a
    obtain ⟨α, β, γ, rfl⟩ := hN.exists_of_mem h ha
    refine ⟨i α * (i u' * t * Y) + i β * (i π ^ c * t) + i γ * i π ^ c, ?_, ?_⟩
    · exact B.add_mem (B.add_mem (B.mul_mem (h4 _) (B.mul_mem (B.mul_mem (h4 _) h2) h1))
        (B.mul_mem (h4 _) (B.mul_mem (B.pow_mem (h4 _) _) h2)))
        (B.mul_mem (h4 _) (B.pow_mem (h4 _) _))
    · change i (α * π + β * x + γ * y) = _
      rw [map_add, map_add, map_mul, map_mul, map_mul, hxt, hyt]
      linear_combination i α * hπt

end Finite

section Infinite

variable {M : Type*} [IsDomain A] [IsLocalRing A] [Field M] [Algebra A M] [IsFractionRing A M]
  {π : A} {P Q : Ideal A}

variable (A) in
/-- The valuation ring of elements of `M` that belong to almost every ring of the sequence,
where almost every is measured by the ultrafilter `U`. -/
def ultraLimit (U : Ultrafilter ℕ) (R : ℕ → ValuationSubring M) : ValuationSubring M where
  carrier := {z | ∀ᶠ n in (U : Filter ℕ), z ∈ R n}
  mul_mem' := fun ha hb => by filter_upwards [ha, hb] with n h h' using (R n).mul_mem _ _ h h'
  one_mem' := .of_forall fun n => (R n).one_mem
  add_mem' := fun ha hb => by filter_upwards [ha, hb] with n h h' using (R n).add_mem _ _ h h'
  zero_mem' := .of_forall fun n => (R n).zero_mem
  neg_mem' := fun ha => by filter_upwards [ha] with n h using (R n).neg_mem _ h
  mem_or_inv_mem' := fun z =>
    Ultrafilter.eventually_or.mp (.of_forall fun n => (R n).mem_or_inv_mem z)

/-- **Infinite thickness, existence.** If there are generators at every level, some valuation ring
dominates `A` and gives the elements of the `n`-th symbolic powers of `P` and `Q` at least the value
of `π ^ n`. (In fact the thickness is finite if `A` is a local ring of a model of a smooth
curve; the argument does not need that.) -/
theorem IsNode.exists_dominates_of_infinite [IsIntegrallyClosed A] (hN : IsNode π P Q)
    [P.IsPrime] [Q.IsPrime] (h : ∀ n, ∃ x y c, Level π P Q n x y c) :
    ∃ R : ValuationSubring M, Dominates A R ∧
      ∀ n, ∀ a ∈ symb π P n ⊔ symb π Q n, algebraMap A M a / algebraMap A M π ^ n ∈ R := by
  let i := algebraMap A M
  have hi : Function.Injective i := IsFractionRing.injective A M
  have hπ0 : i π ≠ 0 := (map_ne_zero_iff i hi).mpr hN.ne_zero
  have key (n : ℕ) : ∃ R : ValuationSubring M, Dominates A R ∧
      ∀ k ≤ n, ∀ a ∈ symb π P k ⊔ symb π Q k, i a / i π ^ k ∈ R := by
    wlog hn : n ≠ 0 generalizing n
    · obtain ⟨R, hR, h⟩ := this (n + 1) (by omega)
      exact ⟨R, hR, fun k hk => h k (by omega)⟩
    obtain ⟨x, y, c, hl⟩ := h (2 * n + 1)
    have hx := hl.x_notMem hN
    have hy := hl.y_notMem hN
    have hx0 : i x ≠ 0 := (map_ne_zero_iff i hi).mpr fun h0 => hx (h0 ▸ P.zero_mem)
    have hxy : i x * i y = i π ^ (2 * n + 1) * i c := by rw [← map_mul, hl.2.2, map_mul, map_pow]
    let t : M := i x / i π ^ (n + 1)
    have hxt : i x = i π ^ (n + 1) * t := by
      simp only [t]
      field_simp
    have ht0 : t ≠ 0 := div_ne_zero hx0 (pow_ne_zero _ hπ0)
    have hyt : i y = i π ^ n * (i c * t⁻¹) := by
      have : i y = i π ^ (2 * n + 1) * i c / i x := by rw [eq_div_iff hx0, mul_comm, hxy]
      rw [this]
      simp only [t]
      field_simp
      ring
    have ht1 : t ∉ i.range := by
      rintro ⟨a, ha⟩
      refine hx ?_
      have : x = π * (π ^ n * a) := hi (by
        rw [map_mul, map_mul, map_pow, ha, hxt]
        ring)
      rw [this]
      exact P.mul_mem_right _ hN.mem_left
    obtain ⟨R, hR, ht⟩ : ∃ R : ValuationSubring M, Dominates A R ∧
        ResidueTranscendental A R t := by
      by_cases ht2 : t⁻¹ ∈ i.range
      · exfalso
        obtain ⟨a, ha⟩ := ht2
        -- `x` divides `π ^ (n + 1)`, so `y` is divisible by `π ^ n`
        have h1 : a * x = π ^ (n + 1) := hi (by
          rw [map_mul, map_pow, ha, hxt, mul_left_comm, inv_mul_cancel₀ ht0, mul_one])
        have h2 : π ^ (n + 1) * y = π ^ (n + 1) * (π ^ n * (a * c)) := by
          rw [← h1]
          linear_combination a * hl.2.2 - π ^ n * a * c * h1
        have h3 := mul_left_cancel₀ (pow_ne_zero _ hN.ne_zero) h2
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
        refine hy (h3 ▸ ?_)
        rw [pow_succ', mul_assoc]
        exact Q.mul_mem_right _ hN.mem_right
      · exact exists_dominates ht1 ht2
    have hiR (a : A) : i a ∈ R := (R.valuation_le_one_iff _).mp (hR.1 a)
    have htR : t ∈ R := (R.valuation_le_one_iff _).mp ht.eq_one.le
    have htR' : t⁻¹ ∈ R := (R.valuation_le_one_iff _).mp ht.inv.eq_one.le
    refine ⟨R, hR, fun k hk a ha => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp ha
    have hl' : x * y = π ^ k * (π ^ (k + 2 * j + 1) * c) := by
      rw [hl.2.2]
      ring
    obtain ⟨a, b, rfl⟩ := exists_of_mem_symb hN.ne_zero hl.1 hx hl' hp
    obtain ⟨a', b', rfl⟩ := exists_of_mem_symb hN.ne_zero hl.2.1 hy
      (by rw [mul_comm]; exact hl') hq
    have h1 : i (a * π ^ k + b * y + (a' * π ^ k + b' * x)) / i π ^ k =
        i a + i b * (i π ^ j * (i c * t⁻¹)) + (i a' + i b' * (i π ^ (j + 1) * t)) := by
      rw [div_eq_iff (pow_ne_zero _ hπ0)]
      simp only [map_add, map_mul, map_pow]
      rw [hxt, hyt]
      ring
    rw [h1]
    have hπR (j : ℕ) : i π ^ j ∈ R := R.toSubring.pow_mem (hiR π) j
    exact R.add_mem _ _ (R.add_mem _ _ (hiR _) (R.mul_mem _ _ (hiR _) (R.mul_mem _ _ (hπR _)
      (R.mul_mem _ _ (hiR _) htR')))) (R.add_mem _ _ (hiR _) (R.mul_mem _ _ (hiR _)
      (R.mul_mem _ _ (hπR _) htR)))
  choose R hR hRn using key
  let U : Ultrafilter ℕ := .of Filter.atTop
  refine ⟨ultraLimit U R, ⟨fun a => ?_, fun a ha => ?_⟩, fun n a ha => ?_⟩
  · rw [ValuationSubring.valuation_le_one_iff]
    exact .of_forall fun n => ((R n).valuation_le_one_iff _).mp ((hR n).1 a)
  · rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have ha0' : i a ≠ 0 := (map_ne_zero_iff i hi).mpr ha0
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
      or_iff_right ha0']
    intro hmem
    obtain ⟨n, hn⟩ := hmem.exists
    exact ((R n).mem_nonunits_iff_or.mp ((hR n).2 a ha)).resolve_left ha0' hn
  · have h1 : ∀ᶠ m in (U : Filter ℕ), n ≤ m := Ultrafilter.of_le _ (Filter.eventually_ge_atTop n)
    filter_upwards [h1] with m hm using hRn m n hm a ha

/-- An element outside the `n`-th symbolic powers has the value of a power of `π`. -/
private theorem IsNode.exists_eq_pow_mul (hN : IsNode π P Q) [P.IsPrime] [Q.IsPrime]
    (h : ∀ n, ∃ x y c, Level π P Q n x y c) {a : A}
    (ha : ¬ ∀ n, a ∈ symb π P n ⊔ symb π Q n) : ∃ (n : ℕ) (g : M),
      algebraMap A M a = algebraMap A M π ^ n * g ∧ ∀ R : ValuationSubring M, Dominates A R →
        (∀ n, ∀ a ∈ symb π P n ⊔ symb π Q n, algebraMap A M a / algebraMap A M π ^ n ∈ R) →
        R.valuation g = 1 := by
  classical
  let i := algebraMap A M
  have hi : Function.Injective i := IsFractionRing.injective A M
  have hπ0 : i π ≠ 0 := (map_ne_zero_iff i hi).mpr hN.ne_zero
  have hπm : π ∈ maximalIdeal A := hN.sup ▸ Ideal.mem_sup_left hN.mem_left
  -- the last level at which `a` lies in the symbolic powers
  push Not at ha
  obtain ⟨n, hn1, hn2⟩ : ∃ n, a ∈ symb π P n ⊔ symb π Q n ∧
      a ∉ symb π P (n + 1) ⊔ symb π Q (n + 1) := by
    have h0 := Nat.find_spec ha
    have hne : Nat.find ha ≠ 0 := by
      intro h1
      rw [h1] at h0
      exact h0 (Ideal.mem_sup_left ⟨1, Ideal.IsPrime.one_notMem inferInstance, by simp⟩)
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hne
    refine ⟨n, ?_, hn ▸ h0⟩
    by_contra h2
    exact Nat.find_min ha (by omega) h2
  obtain ⟨x, y, c, hl⟩ := h (n + 1)
  have hx := hl.x_notMem hN
  have hy := hl.y_notMem hN
  have hl' : x * y = π ^ n * (π * c) := by rw [hl.2.2]; ring
  have hyJ : y ∈ symb π P (n + 1) ⊔ symb π Q (n + 1) := Ideal.mem_sup_left ⟨x, hx, c, hl.2.2⟩
  have hxJ : x ∈ symb π P (n + 1) ⊔ symb π Q (n + 1) :=
    Ideal.mem_sup_right ⟨y, hy, c, by rw [mul_comm]; exact hl.2.2⟩
  have hπJ : π ^ (n + 1) ∈ symb π P (n + 1) ⊔ symb π Q (n + 1) :=
    Ideal.mem_sup_left (pow_mem_symb π P _)
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hn1
  obtain ⟨α, β, rfl⟩ := exists_of_mem_symb hN.ne_zero hl.1 hx hl' hp
  obtain ⟨α', β', rfl⟩ := exists_of_mem_symb hN.ne_zero hl.2.1 hy
    (by rw [mul_comm]; exact hl') hq
  have hε : α + α' ∉ maximalIdeal A := by
    intro hε
    obtain ⟨a₁, a₂, a₃, h1⟩ := hN.exists_of_mem hl hε
    refine hn2 ?_
    rw [show α * π ^ n + β * y + (α' * π ^ n + β' * x) =
      a₁ * π ^ (n + 1) + (a₂ * π ^ n + β') * x + (a₃ * π ^ n + β) * y by
        linear_combination π ^ n * h1]
    exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hπJ)
      (Ideal.mul_mem_left _ _ hxJ)) (Ideal.mul_mem_left _ _ hyJ)
  refine ⟨n, i (α + α') + i π * (i (β * y + β' * x) / i π ^ (n + 1)), ?_, fun R hR hRn => ?_⟩
  · change i _ = i π ^ n * _
    simp only [map_add, map_mul, map_pow]
    field_simp
    ring
  · have h1 : R.valuation (i (β * y + β' * x) / i π ^ (n + 1)) ≤ 1 :=
      (R.valuation_le_one_iff _).mpr (hRn _ _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hyJ)
        (Ideal.mul_mem_left _ _ hxJ)))
    have h2 : R.valuation (i (α + α')) = 1 :=
      Valuation.Integers.one_of_isUnit' (notMem_maximalIdeal.mp hε) hR.1
    rw [Valuation.map_add_eq_of_lt_left _ ?_, h2]
    rw [h2, map_mul]
    exact mul_lt_one_of_lt_of_le (hR.2 π hπm) h1

/-- If `q` is a prime ideal of height at most `1` of a noetherian integrally closed domain, then
every quotient of elements can be written with numerator or denominator outside `q`. -/
theorem exists_notMem_of_height_le_one {B : Type*} [CommRing B] [IsDomain B] [IsNoetherianRing B]
    [IsIntegrallyClosed B] (q : Ideal B) [q.IsPrime] (hq : q.height ≤ 1) {a b : B} (hb : b ≠ 0) :
    ∃ r s, s ≠ 0 ∧ a * s = r * b ∧ (r ∉ q ∨ s ∉ q) := by
  let L := Localization.AtPrime q
  have hLi : IsIntegrallyClosed L :=
    isIntegrallyClosed_of_isLocalization L _ q.primeCompl_le_nonZeroDivisors
  have hL : ValuationRing L := by
    by_cases hf : IsField L
    · let := hf.toField
      infer_instance
    have h4 : IsIntegrallyClosed L ∧ ∃! P : Ideal L, P ≠ ⊥ ∧ P.IsPrime := by
      refine ⟨inferInstance, maximalIdeal L,
        ⟨fun h => hf (isField_iff_maximalIdeal_eq.mpr h), inferInstance⟩, fun p hp => ?_⟩
      have := hp.2
      by_contra hne
      have hlt : p < maximalIdeal L := lt_of_le_of_ne (le_maximalIdeal_of_isPrime p) hne
      have hht : (maximalIdeal L).height ≤ 1 := by
        rwa [← IsLocalization.height_under q.primeCompl,
          IsLocalization.AtPrime.under_maximalIdeal L q]
      have h1 := (Ideal.height_strict_mono_of_isPrime hlt).trans_le hht
      rw [Order.lt_one_iff, Ideal.height_eq_zero_iff_eq_bot] at h1
      exact hp.1 h1
    exact ((IsDiscreteValuationRing.TFAE L hf).out 4 2).mp h4
  have hinj : Function.Injective (algebraMap B L) :=
    IsLocalization.injective L q.primeCompl_le_nonZeroDivisors
  rcases ValuationRing.dvd_total (algebraMap B L a) (algebraMap B L b) with ⟨z, hz⟩ | ⟨z, hz⟩
  · obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z
    have h1 : b * s = a * r := hinj (by
      rw [map_mul, map_mul, hz, mul_assoc, IsLocalization.mk'_spec])
    refine ⟨s, r, ?_, by rw [← h1, mul_comm], .inl s.2⟩
    rintro rfl
    rw [mul_zero] at h1
    have hs0 : (s : B) ≠ 0 := fun h => s.2 (h ▸ q.zero_mem)
    exact mul_ne_zero hb hs0 h1
  · obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z
    have h1 : a * s = b * r := hinj (by
      rw [map_mul, map_mul, hz, mul_assoc, IsLocalization.mk'_spec])
    exact ⟨r, s, fun h => s.2 (show (s : B) ∈ q from h.symm ▸ q.zero_mem),
      by rw [h1, mul_comm], .inr s.2⟩

/-- **Infinite thickness, uniqueness.** At most one valuation ring is as in
`IsNode.exists_dominates_of_infinite`. The elements of `A` outside the intersection `q` of the
symbolic powers have the value of a power of `π`. The ideal `q` is prime, and of height at most `1`
since the maximal ideal is minimal over `(π, x + y)`. So `A_q` is a valuation ring, and every
quotient of elements of `A` can be written with numerator or denominator outside `q`. -/
theorem IsNode.le_of_infinite [IsNoetherianRing A] [IsIntegrallyClosed A] (hN : IsNode π P Q)
    [P.IsPrime] [Q.IsPrime] (h : ∀ n, ∃ x y c, Level π P Q n x y c) {R R' : ValuationSubring M}
    (hR : Dominates A R) (hR' : Dominates A R')
    (hRn : ∀ n, ∀ a ∈ symb π P n ⊔ symb π Q n, algebraMap A M a / algebraMap A M π ^ n ∈ R)
    (hRn' : ∀ n, ∀ a ∈ symb π P n ⊔ symb π Q n, algebraMap A M a / algebraMap A M π ^ n ∈ R') :
    R ≤ R' := by
  classical
  let i := algebraMap A M
  have hi : Function.Injective i := IsFractionRing.injective A M
  have hπ0 : i π ≠ 0 := (map_ne_zero_iff i hi).mpr hN.ne_zero
  have hπm : π ∈ maximalIdeal A := hN.sup ▸ Ideal.mem_sup_left hN.mem_left
  have hπR : R.valuation (i π) < 1 := hR.2 π hπm
  have hπR' : R'.valuation (i π) < 1 := hR'.2 π hπm
  let q : Ideal A := ⨅ n, symb π P n ⊔ symb π Q n
  have hq (a : A) : a ∈ q ↔ ∀ n, a ∈ symb π P n ⊔ symb π Q n := Ideal.mem_iInf
  -- a unit is not divisible by `π`
  have hdiv {g : M} (hg : R.valuation g = 1) : g / i π ∉ R := by
    rw [← R.valuation_le_one_iff, map_div₀, hg, one_div]
    refine _root_.not_le.mpr ?_
    exact (one_lt_inv₀ ((Valuation.pos_iff _).mpr hπ0)).mpr hπR
  have hqp : q.IsPrime := by
    refine ⟨fun h1 => ?_, fun {a b} hab => ?_⟩
    · have h2 := hRn 1 1 ((hq 1).mp (h1 ▸ Submodule.mem_top) 1)
      rw [pow_one] at h2
      exact hdiv (by simp) h2
    · by_contra! hcon
      obtain ⟨n, g, hg, hg1⟩ := hN.exists_eq_pow_mul (M := M) h (mt (hq a).mpr hcon.1)
      obtain ⟨k, g', hg', hg1'⟩ := hN.exists_eq_pow_mul (M := M) h (mt (hq b).mpr hcon.2)
      have h2 := hRn _ _ ((hq _).mp hab (n + k + 1))
      refine hdiv (g := g * g') (by rw [map_mul, hg1 R hR hRn, hg1' R hR hRn, one_mul]) ?_
      convert h2 using 1
      rw [map_mul, hg, hg']
      change _ = i π ^ n * g * (i π ^ k * g') / i π ^ (n + k + 1)
      field_simp
      ring
  have hπq : π ∉ q := by
    intro hπ
    have h2 := hRn 2 π ((hq π).mp hπ 2)
    refine hdiv (g := 1) (by simp) ?_
    convert h2 using 1
    change _ = i π / i π ^ 2
    field_simp
  have hht : q.height ≤ 1 := by
    obtain ⟨x, y, c, hl⟩ := h 1
    have hxm : x ∈ maximalIdeal A := hN.sup ▸ Ideal.mem_sup_right hl.symm.y_mem
    have hym : y ∈ maximalIdeal A := hN.sup ▸ Ideal.mem_sup_left hl.y_mem
    have h2 : (maximalIdeal A).height ≤ 2 := by
      have hmin : maximalIdeal A ∈ (Ideal.span {π, x + y}).minimalPrimes := by
        refine ⟨⟨inferInstance, ?_⟩, fun p hp _ => ?_⟩
        · rw [Ideal.span_le]
          rintro _ (rfl | rfl)
          exacts [hπm, Ideal.add_mem _ hxm hym]
        · have hp1 := hp.1
          have h3 : π ∈ p := hp.2 (Ideal.subset_span (by simp))
          have h4 : x + y ∈ p := hp.2 (Ideal.subset_span (by simp))
          have h5 : x * y ∈ p := by
            rw [hl.2.2, pow_one]
            exact p.mul_mem_right _ h3
          have h6 : x ∈ p := hp1.mem_of_pow_mem 2 (by
            rw [show x ^ 2 = x * (x + y) - x * y by ring]
            exact p.sub_mem (p.mul_mem_left _ h4) h5)
          have h7 : y ∈ p := (Submodule.add_mem_iff_right _ h6).mp h4
          intro a ha
          obtain ⟨α, β, γ, rfl⟩ := hN.exists_of_mem hl ha
          exact p.add_mem (p.add_mem (p.mul_mem_left _ h3) (p.mul_mem_left _ h6))
            (p.mul_mem_left _ h7)
      have h3 : maximalIdeal A ∈ (Ideal.span (({π, x + y} : Finset A) : Set A)).minimalPrimes := by
        rwa [Finset.coe_pair]
      refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset h3).trans ?_
      exact_mod_cast Finset.card_le_two
    have hlt : q < maximalIdeal A := lt_of_le_of_ne (le_maximalIdeal_of_isPrime q)
      fun h => hπq (h ▸ hπm)
    have h3 := (Ideal.height_strict_mono_of_isPrime hlt).trans_le h2
    exact Order.le_of_lt_add_one (by rwa [one_add_one_eq_two])
  intro z hz
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  obtain ⟨r, s, hs, hrs, hor⟩ := exists_notMem_of_height_le_one q hht (a := a)
    (nonZeroDivisors.ne_zero hb)
  have hzrs : algebraMap A M a / algebraMap A M b = i r / i s := by
    rw [div_eq_div_iff ((map_ne_zero_iff i hi).mpr (nonZeroDivisors.ne_zero hb))
      ((map_ne_zero_iff i hi).mpr hs)]
    exact (map_mul i _ _).symm.trans ((congrArg i hrs).trans (map_mul i _ _))
  rw [hzrs] at hz ⊢
  have hs0 : i s ≠ 0 := (map_ne_zero_iff i hi).mpr hs
  by_cases hsq : s ∈ q
  · -- the numerator has the value of a power of `π`, the denominator a larger one
    exfalso
    obtain ⟨n, g, hg, hg1⟩ := hN.exists_eq_pow_mul (M := M) h
      (mt (hq r).mpr (hor.resolve_right (not_not.mpr hsq)))
    refine hdiv (hg1 R hR hRn) ?_
    convert R.mul_mem _ _ hz (hRn (n + 1) s ((hq s).mp hsq _)) using 1
    change _ = i r / i s * (i s / i π ^ (n + 1))
    rw [show i r = i π ^ n * g from hg]
    field_simp
    ring
  obtain ⟨k, g', hg', hg1'⟩ := hN.exists_eq_pow_mul (M := M) h (mt (hq s).mpr hsq)
  by_cases hrq : r ∈ q
  · have h1 : i r / i s = i r / i π ^ k * g'⁻¹ := by
      rw [show i s = i π ^ k * g' from hg', div_mul_eq_div_div, div_eq_mul_inv]
    rw [h1]
    refine R'.mul_mem _ _ (hRn' k r ((hq r).mp hrq k)) ((R'.valuation_le_one_iff _).mp ?_)
    rw [map_inv₀, hg1' R' hR' hRn', inv_one]
  · obtain ⟨n, g, hg, hg1⟩ := hN.exists_eq_pow_mul (M := M) h (mt (hq r).mpr hrq)
    rw [show i r = i π ^ n * g from hg, show i s = i π ^ k * g' from hg'] at hz ⊢
    exact div_mem_of_pow hπR hπ0 hπR' (hg1 R hR hRn) (hg1 R' hR' hRn') (hg1' R hR hRn)
      (hg1' R' hR' hRn') hz

/-- **The invariant valuation at a node.** Let `A` be a noetherian integrally closed local domain
with field of fractions `M`, and `P`, `Q`, `π` as in `IsNode`. Some valuation ring of `M` dominates
`A` and is preserved by all automorphisms of `M` that preserve `A` and the pair `{P, Q}`.

This combines the finite and infinite thickness cases in the local construction for the
fixed-node argument of Pop–Stix, arXiv:1111.1354v1, §5.2, Lemmas 32 and 33. -/
theorem IsNode.exists_invariant [IsNoetherianRing A] [IsIntegrallyClosed A] (hN : IsNode π P Q) :
    ∃ R : ValuationSubring M, Dominates A R ∧ ∀ (σ : M ≃+* M) (s : A ≃+* A),
      (∀ a, σ (algebraMap A M a) = algebraMap A M (s a)) →
      ((P.comap s = P ∧ Q.comap s = Q) ∨ (P.comap s = Q ∧ Q.comap s = P)) →
      R.comap (σ : M →+* M) = R := by
  rcases hN.finite_or_infinite with ⟨e, he, x, y, u, h, hu⟩ | h
  · exact h.exists_invariant hN he hu
  have := hN.prime_left
  have := hN.prime_right
  obtain ⟨R, hR, hRn⟩ := hN.exists_dominates_of_infinite (M := M) h
  refine ⟨R, hR, fun σ s hσ hs => ?_⟩
  have hR' := hR.comap hσ
  have hRn' : ∀ n, ∀ a ∈ symb π P n ⊔ symb π Q n,
      algebraMap A M a / algebraMap A M π ^ n ∈ R.comap (σ : M →+* M) := by
    intro n a ha
    obtain ⟨u, hu, hπ⟩ := hN.exists_unit s hs
    have hd : π ∣ s π := ⟨u, hπ⟩
    have h1 : s a ∈ symb π P n ⊔ symb π Q n := by
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp ha
      rw [map_add]
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Submodule.add_mem_sup (map_mem_symb s h1 hd hp) (map_mem_symb s h2 hd hq)
      · exact add_comm (s q) (s p) ▸
          Submodule.add_mem_sup (map_mem_symb s h1 hd hq) (map_mem_symb s h2 hd hp)
    have h2 := hRn n _ h1
    rw [← R.valuation_le_one_iff, map_div₀, map_pow] at h2
    rw [← ValuationSubring.valuation_le_one_iff, valuation_comap_le_one_iff, map_div₀, map_pow,
      hσ, hσ, hπ, map_div₀, map_pow, map_mul, map_mul,
      Valuation.Integers.one_of_isUnit' hu hR.1, mul_one]
    exact h2
  exact le_antisymm (hN.le_of_infinite h hR' hR hRn' hRn) (hN.le_of_infinite h hR hR' hRn hRn')

end Infinite

end SectionConjecture.NodeMiddle
