import SectionConjecture.AbelianVarieties.ReductionOdd
import SectionConjecture.PartI.BoundedDifferent
import SectionConjecture.PartI.SplitNear.DivisionPoint

/-!
# Uniqueness of division on the formal ball

Draft §4, `splitlocal.tex` l.229–247 and l.264–268. Over the integers of `ℂ_p`,
a point of the formal `p`-ball killed by an odd `p` vanishes modulo every power of
`p`. The finite-difference calculation in `ReductionOdd` gives the induction step.
Consequently division on this ball is unique and the correction of a rational
point is fixed by the automorphisms preserving its field and the valuation.
-/

noncomputable section

-- Use the same completion instance for ℂ_p as in BoundedDifferent.
attribute [local instance 2000] Valued.completable

namespace SectionConjecture.SplitLocal

open AlgebraicGeometry CategoryTheory LocalCover ReductionKernel

/-- At odd `p`, multiplication by `p` is injective on the formal `p`-ball (draft §4,
`splitlocal.tex` l.264–268). For a point killed by `p`, vanishing modulo `p^a` forces
vanishing modulo `p^{a+1}` by examining multiplication in the quotient modulo `p^{a+2}`. -/
theorem eq_zero_of_nsmul_eq_zero_of_reductionMod_eq_zero (p : ℕ) [Fact p.Prime] {k : Type}
    [Field k] [Algebra k ℂ_[p]] (hp : p ≠ 2) {A : SAV.AbVar k}
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p]))) {y : A.Point ℂ_[p]}
    (hy : 𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)}) y = 0)
    (h : p • y = 0) : y = 0 := by
  let I (a : ℕ) : Ideal (PadicComplexInt p) := Ideal.span {(p : PadicComplexInt p) ^ a}
  have hle {a b : ℕ} (hab : a ≤ b) : I b ≤ I a :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ hab)
  have hp0 : (p : PadicComplexInt p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpOdd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hred (a : ℕ) :
      𝒜.reductionMod (comap_padicComplexInt p) (I (a + 1)) y = 0 := by
    induction a with
    | zero =>
      have hI : I 1 = Ideal.span {(p : PadicComplexInt p)} := by
        change Ideal.span {(p : PadicComplexInt p) ^ 1} = _
        rw [pow_one]
      exact (congrArg (fun J => 𝒜.reductionMod (comap_padicComplexInt p) J y = 0) hI).mpr hy
    | succ a ih =>
      let S := (PadicComplexInt p) ⧸ I (a + 3)
      let g : S →+* (PadicComplexInt p) ⧸ I (a + 1) :=
        Ideal.Quotient.factor (hle (by omega))
      let j : S →+* (PadicComplexInt p) ⧸ I (a + 2) :=
        Ideal.Quotient.factor (hle (by omega))
      let π := Ideal.Quotient.mk (I (a + 3))
      have hker (s : S) (hs : g s = 0) :
          ∃ w, s = π ((p : PadicComplexInt p) ^ (a + 1) * w) := by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective s
        change Ideal.Quotient.mk (I (a + 1)) u = 0 at hs
        simp only [Ideal.Quotient.eq_zero_iff_mem, I, Ideal.mem_span_singleton] at hs
        obtain ⟨w, rfl⟩ := hs
        exact ⟨w, rfl⟩
      have h₃ (s t u : S) (hs : g s = 0) (ht : g t = 0) (hu : g u = 0) :
          s * t * u = 0 := by
        obtain ⟨w, rfl⟩ := hker s hs
        obtain ⟨w', rfl⟩ := hker t ht
        obtain ⟨w'', rfl⟩ := hker u hu
        rw [← map_mul, ← map_mul]
        change Ideal.Quotient.mk (I (a + 3)) _ = 0
        simp only [Ideal.Quotient.eq_zero_iff_mem, I, Ideal.mem_span_singleton]
        refine (pow_dvd_pow _ (show a + 3 ≤ a + 1 + (a + 1) + (a + 1) by omega)).trans
          ⟨w * w' * w'', ?_⟩
        simp only [pow_add]
        ring
      have h₂ (s t : S) (hs : g s = 0) (ht : g t = 0) : (p : S) * s * t = 0 := by
        obtain ⟨w, rfl⟩ := hker s hs
        obtain ⟨w', rfl⟩ := hker t ht
        rw [← map_natCast π, ← map_mul, ← map_mul]
        change Ideal.Quotient.mk (I (a + 3)) _ = 0
        simp only [Ideal.Quotient.eq_zero_iff_mem, I, Ideal.mem_span_singleton]
        refine (pow_dvd_pow _ (show a + 3 ≤ a + 1 + (a + 1) + 1 by omega)).trans
          ⟨w * w', ?_⟩
        simp only [pow_add, pow_one]
        ring
      have hj (s : S) (hs : (p : S) * s = 0) : j s = 0 := by
        obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective s
        change (p : S) * π u = 0 at hs
        rw [← map_natCast π, ← map_mul] at hs
        change Ideal.Quotient.mk (I (a + 3)) ((p : PadicComplexInt p) * u) = 0 at hs
        simp only [Ideal.Quotient.eq_zero_iff_mem, I, Ideal.mem_span_singleton] at hs
        obtain ⟨w, hw⟩ := hs
        change Ideal.Quotient.mk (I (a + 2)) u = 0
        simp only [Ideal.Quotient.eq_zero_iff_mem, I, Ideal.mem_span_singleton]
        refine ⟨w, mul_left_cancel₀ hp0 ?_⟩
        change (p : PadicComplexInt p) * u = (p : PadicComplexInt p) ^ ((a + 2) + 1) * w at hw
        rwa [pow_succ', mul_assoc] at hw
      have hP : 𝒜.pointMap g rfl (𝒜.reductionMod (comap_padicComplexInt p) (I (a + 3)) y) = 0 :=
        (reductionMod_factor 𝒜 _ (hle (by omega : a + 1 ≤ a + 3)) y).trans ih
      have hpP : p • 𝒜.reductionMod (comap_padicComplexInt p) (I (a + 3)) y = 0 := by
        rw [← map_nsmul, h, map_zero]
      have hnext :=
        pointMap_eq_zero_of_odd_nsmul_eq_zero 𝒜 hpOdd g j (Ideal.Quotient.factor_surjective _)
          h₃ h₂ hj _ hP hpP
      exact (reductionMod_factor 𝒜 _ (hle (by omega : a + 2 ≤ a + 3)) y).symm.trans hnext
  apply eq_zero_of_forall_reductionMod_eq_zero p 𝒜
  intro m
  cases m with
  | zero =>
    have h₀ : 𝒜.reductionMod (comap_padicComplexInt p) (I 1) y =
        𝒜.reductionMod (comap_padicComplexInt p) (I 1) 0 :=
      (hred 0).trans (map_zero _).symm
    simpa only [map_zero] using reductionMod_eq_of_le 𝒜 _ (hle (Nat.zero_le 1)) h₀
  | succ a => exact hred a

/-- The formal `p`-ball has no nonzero points of `p`-power torsion for odd `p`
(draft §4, `splitlocal.tex` l.264–268). -/
theorem eq_zero_of_pow_smul_eq_zero (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra k ℂ_[p]] (hp : p ≠ 2) {A : SAV.AbVar k}
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p]))) {y : A.Point ℂ_[p]}
    (hy : 𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)}) y = 0)
    {b : ℕ} (h : p ^ b • y = 0) : y = 0 := by
  induction b generalizing y with
  | zero => simpa using h
  | succ b ih =>
    apply eq_zero_of_nsmul_eq_zero_of_reductionMod_eq_zero p hp 𝒜 hy
    apply ih
    · rw [map_nsmul, hy, nsmul_zero]
    · simpa only [pow_succ', mul_nsmul] using h

section Galois

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  {A : SAV.AbVar k} (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p])))

/-- The formal `p`-ball of a good model over the base field is stable under every
automorphism preserving the integers of `ℂ_p`. -/
theorem reductionMod_eq_zero_map (σ : ℂ_[p] ≃ₐ[k] ℂ_[p])
    (hσ : ∀ x, σ x ∈ PadicComplexInt p ↔ x ∈ PadicComplexInt p) {y : A.Point ℂ_[p]}
    (hy : 𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)}) y = 0) :
    𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)})
      (A.map (σ : ℂ_[p] →ₐ[k] ℂ_[p]) y) = 0 := by
  let I := Ideal.span {(p : PadicComplexInt p)}
  let j := Ideal.Quotient.mk I
  let τ : PadicComplexInt p →+* PadicComplexInt p := restrictValuationSubring σ hσ
  have hW := comap_padicComplexInt p (k := k)
  have he := 𝒜.integralPoint_map hW hW (σ : ℂ_[p] →ₐ[k] ℂ_[p]) τ (fun _ => rfl) y
  let t := (𝒜.integralPointEquiv hW).symm (𝒜.genericPoint y)
  change 𝒜.pointMap j rfl t = 0 at hy
  change 𝒜.pointMap j rfl ((𝒜.integralPointEquiv hW).symm (𝒜.genericPoint _)) = 0
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (PadicComplexInt p ⧸ I) →+* (PadicComplexInt p ⧸ I),
      ψ.comp j = j.comp τ := by
    refine ⟨Ideal.Quotient.lift I (j.comp τ) (fun x hx => ?_), rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [RingHom.comp_apply, map_mul, map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  have hψ' : ψ.comp (j.comp (integralMap hW)) = j.comp (integralMap hW) := by
    rw [← RingHom.comp_assoc, hψ, RingHom.comp_assoc,
      show τ.comp (integralMap hW) = integralMap hW from
        restrictValuationSubring_comp_integralMap hW σ hσ]
  rw [he, pointMap_pointMap, 𝒜.pointMap_congr' hψ.symm,
    ← pointMap_pointMap 𝒜 j ψ rfl hψ', hy, map_zero]

end Galois

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]

/-- Each multiplication by `p` gains one level of congruence, starting at an
arbitrary positive precision (draft §4, l.229–231). -/
theorem reductionMod_pow_nsmul_eq_of_congr {A : SAV.AbVar k}
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p]))) (b s : ℕ)
    {x y : A.Point ℂ_[p]}
    (h : 𝒜.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (s + 1)}) x =
      𝒜.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (s + 1)}) y) :
    𝒜.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (b + s + 1)}) (p ^ b • x) =
      𝒜.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (b + s + 1)}) (p ^ b • y) := by
  rw [← sub_eq_zero, ← map_sub, ← smul_sub]
  rw [← sub_eq_zero, ← map_sub] at h
  induction b with
  | zero => rw [Nat.zero_add, pow_zero, one_smul]; exact h
  | succ b ih =>
    rw [show b + 1 + s + 1 = b + s + 1 + 1 by omega, pow_succ' p b, mul_smul]
    exact reductionMod_nsmul_p_eq_zero p 𝒜 (by omega) ih

/-- Descend the unique correction on the formal ball to the field of the
point being divided (draft §4, l.233–238). -/
theorem exists_correction_of_division [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [IsScalarTower ℚ_[p] k ℂ_[p]] (hp : p ≠ 2) {A : SAV.AbVar k}
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
    (L : IntermediateField k ℂ_[p]) (hL : FiniteDimensional k L) (b s : ℕ) (v : A.Point L)
    (y : A.Point ℂ_[p])
    (hy : 𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)}) y = 0)
    (hyv : p ^ (b + s) • y = A.map L.val v) :
    ∃ w : A.Point L, p ^ b • w = v ∧
      𝒜.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (s + 1)}) (A.map L.val w) = 0 := by
  obtain ⟨y', hy'⟩ : ∃ y' : A.Point L, A.map L.val y' = y := by
    apply exists_map_val_eq_of_fixed_division p L hL (p ^ (b + s))
      (pow_pos (Fact.out : p.Prime).pos _) v y hyv
    intro σ hσ hfix
    have hc : (σ : ℂ_[p] →ₐ[k] ℂ_[p]).comp L.val = L.val :=
      AlgHom.ext fun x => hfix _ x.property
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_smul_eq_zero p hp 𝒜 (b := b + s)
    · rw [map_sub, reductionMod_eq_zero_map p 𝒜 σ hσ hy, hy, sub_zero]
    · rw [smul_sub, ← map_nsmul, hyv, ← SAV.AbVar.map_comp, hc, sub_self]
  refine ⟨p ^ s • y', A.map_injective L.val ?_, ?_⟩
  · rw [← mul_smul, ← pow_add, map_nsmul, hy', hyv]
  · have h := reductionMod_pow_nsmul_eq p 𝒜 s (x := y) (y := 0)
      (by rw [hy, map_zero])
    rw [map_nsmul, hy', h, smul_zero, map_zero]

end SectionConjecture.SplitLocal
