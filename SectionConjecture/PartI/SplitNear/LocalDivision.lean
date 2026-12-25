import SectionConjecture.PartI.SplitNear.FormalDivision
import SectionConjecture.PartI.SplitNear.DiskInterpolation
import SectionConjecture.Foundations.PointsSeparated
import SectionConjecture.PartI.UnramifiedReduction
import OAI.NumberTheory.Transcendence.Shared.ModPower

/-!
# Division on the formal ball over a complete local domain (#1821)

Draft §4, `splitlocal.tex` l.255–257 and l.264–268: on the disk `R = O_E[[w]]` the point
`ι(x(t)) - ι(x')` lies in the formal `p^{b+1}`-ball of `𝒜`, and it is divided by `p^b` inside the
formal `p`-ball. The draft does this with the formal logarithm. Here, as for `O_{ℂ_p}` in
`FormalDivision`, the division comes from successive approximation
(`ReductionKernel.exists_approx_division`) and completeness, for any local domain `R` in which `p`
is not zero and that is complete for every power of `p`.

* `existsUnique_limit_of_isAdicComplete`: compatible sequences have unique limits.
* `exists_nsmul_eq_of_pointMap_eq_zero`: division by `p` from the `p^{m+1}`-ball to the
  `p^m`-ball, `m ≥ 1`.
* `exists_pow_smul_eq_of_pointMap_eq_zero`: division by `p^b` from the `p^{b+1}`-ball to the
  `p`-ball.
* `isAdicComplete_powerSeries_intSubring`: `O_E[[w]]` is complete for every power of `p`, for a
  closed subfield `E` of `ℂ_p`.
-/

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture.SplitLocal

open LocalCover

/-- In a ring complete for `(π)`, a sequence with `s (i + 1) ≡ s i` modulo `π^(i+1)` has a unique
limit modulo every `π^(i+1)`. -/
theorem existsUnique_limit_of_isAdicComplete {R : Type*} [CommRing R] {π : R}
    [IsAdicComplete (Ideal.span {π}) R] (s : ℕ → R)
    (hs : ∀ i, Ideal.Quotient.mk (Ideal.span {π ^ (i + 1)}) (s (i + 1)) =
      Ideal.Quotient.mk (Ideal.span {π ^ (i + 1)}) (s i)) :
    ∃! a : R, ∀ i, Ideal.Quotient.mk (Ideal.span {π ^ (i + 1)}) a =
      Ideal.Quotient.mk (Ideal.span {π ^ (i + 1)}) (s i) := by
  simp only [Ideal.Quotient.eq, Ideal.mem_span_singleton] at hs ⊢
  have hcauchy {m n : ℕ} (hmn : m ≤ n) : π ^ (m + 1) ∣ s n - s m := by
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [show s (n + 1) - s m = (s (n + 1) - s n) + (s n - s m) by ring]
      exact dvd_add ((pow_dvd_pow π (by omega)).trans (hs n)) ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {π}) inferInstance (f := s)
    fun {m n} hmn => by
      rw [SModEq.sub_mem, mem_span_singleton_pow_smul_top_iff, ← dvd_neg, neg_sub]
      exact (pow_dvd_pow π (Nat.le_succ m)).trans (hcauchy hmn)
  have hL' (n : ℕ) : π ^ n ∣ s n - L := by
    have h := hL n
    rwa [SModEq.sub_mem, mem_span_singleton_pow_smul_top_iff] at h
  refine ⟨L, fun i => ?_, fun a ha => ?_⟩
  · rw [show L - s i = -(s (i + 1) - L) + (s (i + 1) - s i) by ring]
    exact dvd_add (dvd_neg.mpr (hL' (i + 1))) (hs i)
  · rw [← sub_eq_zero]
    refine IsHausdorff.haus (I := Ideal.span {π}) inferInstance _ fun n => ?_
    rw [SModEq.zero, mem_span_singleton_pow_smul_top_iff]
    cases n with
    | zero => simp
    | succ n =>
      rw [show a - L = (a - s n) - (s (n + 1) - s n) + (s (n + 1) - L) by ring]
      exact dvd_add (dvd_sub (ha n) (hs n)) (hL' (n + 1))

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {f : O →+* R} (p : ℕ)

/-- **Division by `p` on the formal ball over a complete local domain** (draft §4,
`splitlocal.tex` l.264–268). Let `p` be odd and nonzero in the local domain `R`, which is complete
for every power of `p` with local quotients. A point of `𝒜(R)` in the `p^{m+1}`-ball, `m ≥ 1`, is
`p` times a point of the `p^m`-ball.

Proof: `exists_division_of_step`, with the approximations of
`ReductionKernel.exists_approx_division`, limits from `exists_limit_congruent` and separation from
`Spec_hom_ext_of_iInf_eq_bot`. -/
theorem exists_nsmul_eq_of_pointMap_eq_zero (hp : (p : R) ≠ 0) (ho : Odd p)
    (hc : ∀ a : ℕ, IsAdicComplete (Ideal.span {(p : R) ^ (a + 1)}) R)
    (hl : ∀ a : ℕ, IsLocalRing (R ⧸ Ideal.span {(p : R) ^ (a + 1)}))
    {m : ℕ} (hm : 1 ≤ m) {X : 𝒜.PointOf f}
    (hX : 𝒜.pointMap (Ideal.Quotient.mk (Ideal.span {(p : R) ^ (m + 1)})) rfl X = 0) :
    ∃ Y : 𝒜.PointOf f, 𝒜.pointMap (Ideal.Quotient.mk (Ideal.span {(p : R) ^ m})) rfl Y = 0 ∧
      p • Y = X := by
  let I (n : ℕ) : Ideal R := Ideal.span {(p : R) ^ n}
  let red (n : ℕ) : 𝒜.PointOf f →+ 𝒜.PointOf ((Ideal.Quotient.mk (I n)).comp f) :=
    𝒜.pointMap (Ideal.Quotient.mk (I n)) rfl
  have hle {a b : ℕ} (hab : a ≤ b) : I b ≤ I a :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hab)
  have hc₁ : IsAdicComplete (Ideal.span {(p : R)}) R := by
    have h := hc 0
    rwa [zero_add, pow_one] at h
  have lower : ∀ {a b : ℕ}, a ≤ b → ∀ {u v : 𝒜.PointOf f}, red b u = red b v →
      red a u = red a v := by
    intro a b hab u v h
    have e (w : 𝒜.PointOf f) : red a w = 𝒜.pointMap (Ideal.Quotient.factor (hle hab))
        (by rw [← RingHom.comp_assoc, Ideal.Quotient.factor_comp_mk]) (red b w) := by
      rw [pointMap_pointMap]
      exact 𝒜.pointMap_congr (Ideal.Quotient.factor_comp_mk (hle hab)).symm _ _ w
    rw [e u, e v, h]
  have hI : ⨅ n, I n = ⊥ := by
    refine eq_bot_iff.mpr fun x hx => (Ideal.mem_bot).mpr ?_
    refine IsHausdorff.haus (I := Ideal.span {(p : R)}) inferInstance x fun n => ?_
    rw [SModEq.zero, mem_span_singleton_pow_smul_top_iff]
    exact Ideal.mem_span_singleton.mp ((Submodule.mem_iInf _).mp hx n)
  have sep : ∀ {u : 𝒜.PointOf f}, (∀ n, red n u = 0) → u = 0 := by
    intro u hu
    refine Additive.toMul.injective (Over.OverMorphism.ext ?_)
    exact Spec_hom_ext_of_iInf_eq_bot I hI fun n =>
      congrArg (fun z => (Additive.toMul z).left) ((hu n).trans (map_zero (red n)).symm)
  have step : ∀ a : ℕ, 1 ≤ a → ∀ x : 𝒜.PointOf f, red (a + 1) x = 0 →
      ∃ z, red a z = 0 ∧ red (a + 2) (p • z) = red (a + 2) x := by
    intro a ha x hx
    have := hc a
    have := hl a
    obtain ⟨Z, hZ, hZ'⟩ := ReductionKernel.exists_approx_division 𝒜 p hp ho ha x hx
    exact ⟨Z, hZ, (map_nsmul _ _ _).trans hZ'⟩
  have lim : ∀ y : ℕ → 𝒜.PointOf f, (∀ i, red (i + 1) (y (i + 1)) = red (i + 1) (y i)) →
      ∃ z, ∀ i, red (i + 1) z = red (i + 1) (y i) := by
    intro y hy
    have : ∀ i, IsLocalRing (R ⧸ I (i + 1)) := hl
    let q (i : ℕ) := Ideal.Quotient.mk (I (i + 1))
    have hq (i : ℕ) : IsLocalHom (q i) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨g, hg, heq⟩ := exists_limit_congruent q
      (fun s hs => existsUnique_limit_of_isAdicComplete s hs) hq 𝒜.sch.hom (specOver f).hom
      (fun i => (Additive.toMul (y i)).left) (fun i => Over.w (Additive.toMul (y i)))
      (fun i => congrArg (fun z => (Additive.toMul z).left) (hy i))
    exact ⟨Additive.ofMul (Over.homMk g hg), fun i =>
      Additive.toMul.injective (Over.OverMorphism.ext (heq i))⟩
  exact exists_division_of_step red p lower sep step lim hm hX

/-- **Division by `p^b` on the formal ball over a complete local domain** (draft §4,
`splitlocal.tex` l.255–257 and l.264–268). Under the hypotheses of
`exists_nsmul_eq_of_pointMap_eq_zero`, a point of `𝒜(R)` in the `p^{b+1}`-ball is `p^b` times a
point of the `p`-ball.

Proof: induction on `b`, dividing by `p` with `exists_nsmul_eq_of_pointMap_eq_zero`. -/
theorem exists_pow_smul_eq_of_pointMap_eq_zero (hp : (p : R) ≠ 0) (ho : Odd p)
    (hc : ∀ a : ℕ, IsAdicComplete (Ideal.span {(p : R) ^ (a + 1)}) R)
    (hl : ∀ a : ℕ, IsLocalRing (R ⧸ Ideal.span {(p : R) ^ (a + 1)}))
    (b : ℕ) {X : 𝒜.PointOf f}
    (hX : 𝒜.pointMap (Ideal.Quotient.mk (Ideal.span {(p : R) ^ (b + 1)})) rfl X = 0) :
    ∃ v : 𝒜.PointOf f, 𝒜.pointMap (Ideal.Quotient.mk (Ideal.span {(p : R) ^ 1})) rfl v = 0 ∧
      p ^ b • v = X := by
  induction b generalizing X with
  | zero => exact ⟨X, hX, by rw [pow_zero, one_smul]⟩
  | succ b ih =>
    obtain ⟨Y, hY, rfl⟩ := exists_nsmul_eq_of_pointMap_eq_zero 𝒜 p hp ho hc hl
      (Nat.le_add_left 1 b) hX
    obtain ⟨v, hv, rfl⟩ := ih hY
    exact ⟨v, hv, by rw [pow_succ', mul_smul]⟩

open CpExt OAI.NumberTheory.Transcendence in
/-- `O_E[[w]]` is complete for every power of `p`, for a closed subfield `E` of `ℂ_p`: `O_E` is
(`isAdicComplete_intSubring`), and openai/math's `ModPower.seriesAdicComplete` passes completeness
for a principal ideal to power series. -/
theorem isAdicComplete_powerSeries_intSubring (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra k ℂ_[p]] (E : IntermediateField k ℂ_[p]) (hE : IsClosed (E : Set ℂ_[p])) (a : ℕ) :
    IsAdicComplete (Ideal.span {(p : PowerSeries (intSubring p E)) ^ (a + 1)})
      (PowerSeries (intSubring p E)) := by
  have : IsAdicComplete (powerIdeal (p ^ (a + 1)) (intSubring p E)) (intSubring p E) := by
    have h := isAdicComplete_intSubring p E hE a
    rwa [powerIdeal, Nat.cast_pow]
  have h := ModPower.seriesAdicComplete (p ^ (a + 1)) (R := intSubring p E)
  rwa [powerIdeal, Nat.cast_pow] at h

end SectionConjecture.SplitLocal
