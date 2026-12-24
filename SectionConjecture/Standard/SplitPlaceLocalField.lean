import SectionConjecture.AbelianVarieties.GoodModelBaseChangeAV
import SectionConjecture.Standard.KummerDefect
import SectionConjecture.Standard.SplitPlace

/-!
# The local field at a completely split place

Let `σ : K → ℂ_p` be an embedding with image in `ℚ_p`, and `k = localField p σ` the completion of
`K` at the place of `σ`. Then `k = ℚ_p` (`localField_eq_bot`). In the proof of Theorem 5.1
(`thm:metrotower`, `splitglobal.tex` l.66–75) the prime `p` splits completely in `K`, and the
results about the curve over `k` have the following hypotheses on `k`:

* `isDiscreteValuationRing_placeSubring_localField`: `𝒪_k` is a discrete valuation ring;
* `isIntegral_residueFieldMap_localField`: the residue field of `k` is algebraic over that of `K`;
* `exists_norm_localField_eq_zpow`: `‖k^×‖ ⊆ p^ℤ`;
* `adjoin_range_algebraMap_localField`: `k` is generated over `ℚ_p` by `K`. This holds at every
  place.

The first three follow from `SplitPlace.lean`, applied to `k ⊆ ℂ_p` in place of `σ`.
-/

namespace SectionConjecture.Standard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

/-- The completion `k = localField p σ` is generated over `ℚ_p` by the image of `K`. This is the
hypothesis `hk` of `exists_pairMeasure_mul_diffProd_ne_zero`. -/
theorem adjoin_range_algebraMap_localField (σ : K →+* ℂ_[p]) :
    IntermediateField.adjoin ℚ_[p] (Set.range (algebraMap K (localField p σ))) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

/-- The place of `k = localField p σ` in `ℂ_p` lies over the place of `σ`. -/
theorem comap_placeSubring_localField (σ : K →+* ℂ_[p]) :
    (placeSubring p (algebraMap (localField p σ) ℂ_[p])).comap (algebraMap K (localField p σ)) =
      placeSubring p σ :=
  SAVGoodModel.placeSubring_comap p _ _

variable {σ : K →+* ℂ_[p]} (hσ : Set.range σ ⊆ Set.range (algebraMap ℚ_[p] ℂ_[p]))
include hσ

/-- **The completion at a place of `K` with image in `ℚ_p` is `ℚ_p`.** -/
theorem localField_eq_bot : localField p σ = ⊥ :=
  IntermediateField.adjoin_eq_bot_iff.mpr fun _ hx ↦ IntermediateField.mem_bot.mpr (hσ hx)

/-- At a place with image in `ℚ_p`, the completion `k` has image in `ℚ_p`. -/
theorem range_algebraMap_localField_subset :
    Set.range (algebraMap (localField p σ) ℂ_[p]) ⊆ Set.range (algebraMap ℚ_[p] ℂ_[p]) := by
  rintro _ ⟨x, rfl⟩
  exact IntermediateField.mem_bot.mp ((localField_eq_bot hσ).le x.2)

/-- At a place with image in `ℚ_p`, the valuation ring of the completion `k` is a discrete
valuation ring. -/
theorem isDiscreteValuationRing_placeSubring_localField :
    IsDiscreteValuationRing (placeSubring p (algebraMap (localField p σ) ℂ_[p])) :=
  isDiscreteValuationRing_placeSubring (range_algebraMap_localField_subset hσ)

/-- At a place with image in `ℚ_p`, the residue field of the completion `k` is algebraic over
that of `K`: it has `p` elements. This is the hypothesis `hκ` of
`SAVGoodModel.jacobian_reductionPRank_eq`. -/
theorem isIntegral_residueFieldMap_localField :
    (SAVGoodModel.residueFieldMap (algebraMap K (localField p σ))
      (comap_placeSubring_localField σ)).IsIntegral := by
  have : Finite (IsLocalRing.ResidueField
      (placeSubring p (algebraMap (localField p σ) ℂ_[p]))) :=
    Nat.finite_of_card_ne_zero
      ((natCard_residueField_placeSubring (range_algebraMap_localField_subset hσ)).trans_ne
        (Fact.out : p.Prime).ne_zero)
  exact SAVGoodModel.isIntegral_residueFieldMap_of_finite _ _

/-- At a place with image in `ℚ_p`, the norms of the nonzero elements of the completion `k` are
integral powers of `p`. This is the hypothesis `hk` of `SplitLocal.splitnorm`. -/
theorem exists_norm_localField_eq_zpow (x : localField p σ) (hx : x ≠ 0) :
    ∃ m : ℤ, ‖algebraMap (localField p σ) ℂ_[p] x‖ = (p : ℝ) ^ m := by
  obtain ⟨m, hm⟩ := exists_norm_eq_zpow (range_algebraMap_localField_subset hσ) hx
  exact ⟨-m, hm⟩

end SectionConjecture.Standard
