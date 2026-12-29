import SectionConjecture.PartI.InvariantValuation

/-!
# Horizontal valuations fixed by a section

The final descent in Section 7 of *The p-adic section conjecture*.
The section gives invariance on the compositum with the algebraic constants,
so the residue of the restricted place is the ground field.
-/

namespace SectionConjecture.Phase2

/-- A coarsening containing the p-adic integers and the reciprocal of the
residue prime is trivial on the finite extension of the constant field.
This is the horizontal case in the proof of surjectivity of Theorem
`thm:section` in the p-adic section conjecture preprint. -/
theorem algebraMap_mem_of_inv_p_mem (p : ℕ) [Fact p.Prime] {k F : Type}
    [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Field F] [Algebra k F]
    (W : ValuationSubring (Ω F))
    (h : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → algebraMap k (Ω F) (algebraMap ℚ_[p] k a) ∈ W)
    (hp : (p : Ω F)⁻¹ ∈ W) (c : k) : algebraMap k (Ω F) c ∈ W := by
  let j := algebraMap k (Ω F)
  let i := j.comp (algebraMap ℚ_[p] k)
  have hi (a : ℚ_[p]) : i a ∈ W := by
    by_cases ha : a = 0
    · rw [ha, map_zero]
      exact W.zero_mem
    have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hpos)
      (Padic.norm_p_lt_one (p := p))
    have hnorm : ‖(p : ℚ_[p]) ^ n * a‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      exact ((lt_div_iff₀ hpos).mp (by rwa [one_div])).le
    have hb : i ((p : ℚ_[p]) ^ n * a) ∈ W := h _ hnorm
    have hpi : i (((p : ℚ_[p])⁻¹) ^ n) ∈ W := by
      rw [map_pow, map_inv₀, map_natCast]
      exact W.pow_mem hp n
    have hab := W.mul_mem _ _ hpi hb
    rwa [← map_mul, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
      one_pow, one_mul] at hab
  let iW := i.codRestrict W.toSubring hi
  exact LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring
    (IsIntegral.map_of_comp_eq iW j (RingHom.ext fun _ ↦ rfl)
      (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) c))

open _root_.ValuationSubring
open scoped Pointwise

private theorem mem_of_isIntegral_of_base_mem {k L : Type} [Field k] [Field L] [Algebra k L]
    (W : ValuationSubring L) (h : ∀ c : k, algebraMap k L c ∈ W) {x : L}
    (hx : IsIntegral k x) : x ∈ W := by
  let f := (algebraMap k L).codRestrict W.toSubring h
  exact LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring
    (IsIntegral.map_of_comp_eq f (RingHom.id L) (RingHom.ext fun _ ↦ rfl) hx)

/-- A horizontal valuation which contains the ground field also contains
its algebraic closure inside the function field closure. -/
theorem mem_constants_of_base_mem {K F : Type} [Field K] [Field F] [Algebra K F]
    (W : ValuationSubring (Ω F)) (hK : ∀ c : K, algebraMap K (Ω F) c ∈ W)
    (c : Kbar K F) : (c : Ω F) ∈ W :=
  mem_of_isIntegral_of_base_mem W hK (mem_algebraicClosure_iff.mp c.2).isIntegral

/-- A nontrivial horizontal valuation with decomposition group surjecting
onto the absolute Galois group of the constants lies over a rational place.
This is the common descent step in §7 and in the birational case of
Koenigsmann's Proposition 2.4(2). -/
theorem exists_rational_place_of_surjective_decomposition {K F : Type} [Field K] [CharZero K]
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
    (W : ValuationSubring (Ω F)) (hW : W ≠ ⊤)
    (hK : ∀ c : K, algebraMap K (Ω F) c ∈ W)
    (hs : ∀ g : GK K F, ∃ σ ∈ decompositionSubgroup F W, res K F σ = g) :
    ∃ P : Place K F, P.IsRational ∧ LiesOver K F W P := by
  let C := (Kbar K F).toSubfield ⊔ (algebraMap F (Ω F)).fieldRange
  have hproper : ∃ a : F, algebraMap F (Ω F) a ∉ W := by
    by_contra! h
    exact hW (eq_top_iff.mpr fun x _ ↦
      mem_of_isIntegral_of_base_mem W h (Algebra.IsIntegral.isIntegral (R := F) x))
  have hinv (σ : Gal(Ω F / F)) {x : Ω F} (hx : x ∈ C) : σ x ∈ W ↔ x ∈ W := by
    obtain ⟨τ, hτW, hτ⟩ := hs (res K F σ)
    have hagree : C ≤ σ.toRingHom.eqLocusField τ.toRingHom := by
      refine sup_le ?_ ?_
      · intro y hy
        let c : Kbar K F := ⟨y, hy⟩
        change σ (c : Ω F) = τ (c : Ω F)
        rw [← res_apply_coe K F σ c, ← res_apply_coe K F τ c, hτ]
      · rintro _ ⟨y, rfl⟩
        change σ (algebraMap F (Ω F) y) = τ (algebraMap F (Ω F) y)
        rw [σ.commutes, τ.commutes]
    have hfix : τ • W = W := MulAction.mem_stabilizer_iff.mp hτW
    rw [show σ x = τ x from hagree hx]
    simpa only [hfix, AlgEquiv.smul_def] using
      (smul_mem_pointwise_smul_iff (g := τ) (x := x) (S := W))
  exact exists_rational_place_of_invariant_valuation hF W C (mem_constants_of_base_mem W hK)
    le_sup_left le_sup_right hproper hinv

/-- If a section lifts pointwise to the decomposition group of a nontrivial valuation
trivial on the base field, it is the section of a rational place. This is the horizontal
valuation descent in the last paragraph of §7 of *The p-adic section conjecture*. -/
theorem exists_isPointSection_of_horizontal_valuation {K F : Type} [Field K] [CharZero K]
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) (s : GaloisSection K F)
    (W : ValuationSubring (Ω F)) (hW : W ≠ ⊤)
    (hK : ∀ c : K, algebraMap K (Ω F) c ∈ W)
    (hs : ∀ g : GK K F, ∃ σ ∈ decompositionSubgroup F W, (σ : Pi1 K F) = s.toHom g) :
    ∃ P : Place K F, P.IsRational ∧ IsPointSection K F P s := by
  obtain ⟨P, hP, hWP⟩ := exists_rational_place_of_surjective_decomposition hF W hW hK fun g ↦ by
    obtain ⟨σ, hσ, he⟩ := hs g
    exact ⟨σ, hσ, s.isSection g σ he⟩
  exact ⟨P, hP, W, hWP, hs⟩

end SectionConjecture.Phase2
