import SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice
import SectionConjecture.LogBound.JointPlan.Centres.StrictRead
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ModuleFlag
import Mathlib.RingTheory.Localization.Module

/-!
# Recovering the rational weight flag in an adjusted basis

For #2720, trmark 7–31 and the lattice argument in Proof-RankTable.
The columns of the adjusted lattice are rational in the original
presentation. Only the change between two bases of the same adjusted
lattice is asserted to be unimodular.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open Matrix Module

variable {I J M : Type} [Fintype J] [AddCommGroup M]

/-- The columns of a basis of the adjusted lattice, in the original
rational space. The index sets need not be identified in advance. -/
def displayColumns (i : M →ₗ[ℤ] (I → ℚ)) (b : Basis J ℤ M) : Matrix I J ℚ :=
  Matrix.of fun k j => i (b j) k

private abbrev coord (J : Type) : (J → ℤ) →ₗ[ℤ] (J → ℚ) :=
  (Int.castAddHom ℚ).toIntLinearMap.compLeft J

private theorem columns_apply (i : M →ₗ[ℤ] (I → ℚ)) (b : Basis J ℤ M) (z : J → ℤ) :
    displayColumns i b *ᵥ coord J z = i (b.equivFun.symm z) := by
  funext k
  rw [Basis.equivFun_symm_apply, map_sum]
  simp only [Matrix.mulVec, dotProduct, displayColumns, Matrix.of_apply, Finset.sum_apply,
    map_zsmul, zsmul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Full rank here is a rational assertion, even when the index of the
adjustment has an even factor. -/
theorem displayColumns_bijective (i : M →ₗ[ℤ] (I → ℚ)) (hi : Function.Injective i)
    (full : Submodule.span ℚ (Set.range i) = ⊤) (b : Basis J ℤ M) :
    Function.Bijective (displayColumns i b).mulVec := by
  constructor
  · rw [Matrix.mulVec_injective_iff, ← LinearIndependent.iff_fractionRing ℤ ℚ]
    exact b.linearIndependent.map' i (LinearMap.ker_eq_bot.mpr hi)
  · change Function.Surjective (displayColumns i b).mulVecLin
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← full, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    refine ⟨coord J (b.equivFun x), ?_⟩
    rw [Matrix.mulVecLin_apply, columns_apply, b.equivFun.symm_apply_apply]

/-- Applying the common multiple first shows that the adjusted model
has the same rational span as the initial lattice. -/
theorem model_full {Q V : Type} [AddCommGroup Q] [AddCommGroup V]
    (i : M →ₗ[ℤ] (I → ℚ)) (full : Submodule.span ℚ (Set.range i) = ⊤)
    (p : M →ₗ[ℤ] Q) (f : p.ker →ₗ[ℤ] V) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Submodule.span ℚ (Set.range (i.comp (model p f m n).subtype)) = ⊤ := by
  have hd : ((↑(m * n) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.mul_pos hm hn).ne'
  apply top_unique
  rw [← full, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  apply (Submodule.smul_mem_iff _ hd).mp
  rw [Int.cast_smul_eq_zsmul, ← map_zsmul]
  exact Submodule.subset_span ⟨⟨_, Submodule.mem_sup_right ⟨x, trivial, rfl⟩⟩, rfl⟩

variable [DecidableEq J]

private theorem coord_full : Submodule.span ℚ (Set.range (coord J)) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℚ J).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨j, rfl⟩
  refine ⟨Pi.single j 1, ?_⟩
  rw [Pi.basisFun_apply]
  funext k
  change (((Pi.single j 1 : J → ℤ) k : ℤ) : ℚ) = _
  by_cases hk : k = j <;> simp [hk]

/-- Coordinate change between two numberings of the same lattice. -/
def displayChange (a b : Basis J ℤ M) : GL J ℤ where
  val := LinearMap.toMatrix a b LinearMap.id
  inv := LinearMap.toMatrix b a LinearMap.id
  val_inv := by rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
  inv_val := by rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]

theorem displayChange_apply (a b : Basis J ℤ M) (z : J → ℤ) :
    (displayChange a b).val *ᵥ z = b.equivFun (a.equivFun.symm z) := by
  have e := LinearMap.toMatrix_mulVec_repr a b LinearMap.id (a.equivFun.symm z)
  change (displayChange a b).val *ᵥ a.equivFun (a.equivFun.symm z) =
    b.equivFun (a.equivFun.symm z) at e
  rwa [a.equivFun.apply_symm_apply] at e

private theorem change_rat (a b : Basis J ℤ M) (z : J → ℤ) :
    (displayChange a b).val.map (Int.castRingHom ℚ) *ᵥ coord J z =
      coord J (b.equivFun (a.equivFun.symm z)) := by
  rw [← displayChange_apply]
  exact (funext ((Int.castRingHom ℚ).map_mulVec (displayChange a b).val z)).symm

/-- Every rational weight cut is recovered from the adapted integer cuts.
The input to the display is written in an arbitrary initial basis `a` of
the same lattice. It is the integral change from `a` to `b` which enters
the comparison, after pulling the flag back by the rational columns. -/
theorem display_weight (i : M →ₗ[ℤ] (I → ℚ)) (a b : Basis J ℤ M) (R : ℕ)
    (W : ModuleFlag ℚ I) (wt : J → ℤ)
    (adapt : ∀ t : ℝ,
      (((W (-⌊2 * (t - R)⌋)).restrictScalars ℤ).comap i).map b.equivFun.toLinearMap =
        Submodule.pi {j | t < (R : ℝ) + (wt j : ℝ) / 2} ⊥) :
    (W.comap (displayColumns i a)).map ((displayChange a b).val.map (Int.castRingHom ℚ)) =
      FlagInterpolation.std (-wt) := by
  let g := (displayChange a b).val.map (Int.castRingHom ℚ)
  have onto : Function.Surjective g.mulVecLin :=
    (GeneralLinearGroup.toLin (GeneralLinearGroup.map (Int.castRingHom ℚ)
      (displayChange a b))).toLinearEquiv.surjective
  funext k
  let P := (W k).comap (displayColumns i a).mulVecLin
  let Q : Submodule ℚ (J → ℚ) := FlagInterpolation.std (-wt) k
  change P.map g.mulVecLin = Q
  suffices eq : P = Q.comap g.mulVecLin by
    rw [eq, Submodule.map_comap_eq_of_surjective onto]
  let t : ℝ := R + ((-k : ℤ) : ℝ) / 2
  have index : -⌊2 * (t - R)⌋ = k := by
    rw [show 2 * (t - R) = ((-k : ℤ) : ℝ) by unfold t; ring, Int.floor_intCast, neg_neg]
  have cut (j : J) : t < (R : ℝ) + (wt j : ℝ) / 2 ↔ -wt j < k := by
    unfold t
    rw [add_lt_add_iff_left, div_lt_div_iff_of_pos_right (by norm_num), Int.cast_lt]
    omega
  have at_t := adapt t
  rw [index] at at_t
  have ints : (P.restrictScalars ℤ).comap (coord J) =
      ((Q.comap g.mulVecLin).restrictScalars ℤ).comap (coord J) := by
    ext z
    change displayColumns i a *ᵥ coord J z ∈ W k ↔
      (displayChange a b).val.map (Int.castRingHom ℚ) *ᵥ coord J z ∈ Q
    rw [columns_apply, change_rat]
    let y := b.equivFun (a.equivFun.symm z)
    have e : i (a.equivFun.symm z) ∈ W k ↔
        y ∈ Submodule.pi {j | t < (R : ℝ) + (wt j : ℝ) / 2} (⊥ : J → Submodule ℤ ℤ) := by
      rw [← at_t, Submodule.mem_map_equiv]
      unfold y
      rw [b.equivFun.symm_apply_apply]
      rfl
    rw [e]
    change (∀ j, t < (R : ℝ) + (wt j : ℝ) / 2 → y j = 0) ↔
      ∀ j, -wt j < k → ((y j : ℤ) : ℚ) = 0
    simp only [cut, Int.cast_eq_zero]
  exact (span_intersection (coord J) coord_full P).symm.trans
    (by rw [ints, span_intersection _ coord_full])

end SectionConjecture.LogBound.JointPlan.Centres.ClearedLattice
