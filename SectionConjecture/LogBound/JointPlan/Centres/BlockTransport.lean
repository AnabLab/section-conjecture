import SectionConjecture.LogBound.JointPlan.Centres.ScalarTransport

/-!
# Transport of the active display to the split scalar flag

TrRank 325–340. Leave the moving block fixed and apply the prescribed
shear on the independent scalar block. The same permutation puts the
rows and columns back in display order, with no change to entry bounds.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags Equations.Jet Matrix
open scoped Alphabet

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def identityBlock (ι : Type) [Fintype ι] [DecidableEq ι] : BlockFrame ι :=
  ⟨0, 1, isUnit_one⟩

private theorem identityBlock_bounded {C : ℝ} (hC : 1 ≤ C) :
    (identityBlock ι).Bounded C := by
  intro i j
  change ‖(1 : Matrix ι ι ℂ) i j‖ ≤ C ∧ ‖(1 : Matrix ι ι ℂ)⁻¹ i j‖ ≤ C
  rw [inv_one, Matrix.one_apply]
  split_ifs <;> simp [hC, zero_le_one.trans hC]

private def equivBlock (e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) : BlockFrame ι where
  degree := 0
  mat := LinearMap.toMatrix' e.toLinearMap
  unit := LinearMap.isUnit_toMatrix'_iff.mpr ((Module.End.isUnit_iff _).mpr e.bijective)

private theorem equivBlock_inv (e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) :
    (equivBlock e).mat⁻¹ = LinearMap.toMatrix' e.symm.toLinearMap := by
  apply Matrix.inv_eq_right_inv
  change LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1
  rw [← LinearMap.toMatrix'_comp, e.comp_symm, LinearMap.toMatrix'_id]

private theorem equivBlock_bounded {e : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)} {C : ℝ}
    (bounds : ∀ i j, ‖e (Pi.single j 1) i‖ ≤ C ∧ ‖e.symm (Pi.single j 1) i‖ ≤ C) :
    (equivBlock e).Bounded C := by
  intro i j
  rw [equivBlock_inv]
  exact bounds i j

end

variable {W I X O : FI} {h d R : ℕ}

local notation "Z" => systems W h d R I X O
local notation "L" => ListIndex (Systems.shape Z)

variable {H : Ranks.Hodge h d R} {A : HodgeData (Systems.shape Z) H} {arc : Bool}
  {p : Location A arc} (E : Extension p) (j : Fin R)

/-- The shear on the full display, in its original order. -/
def blockTransport : Matrix L L ℂ :=
  (blockMatrix Z (identityBlock W.α) (equivBlock (scalarTransport E j))).mat

theorem blockTransport_unit : IsUnit (blockTransport E j) :=
  (blockMatrix Z (identityBlock W.α) (equivBlock (scalarTransport E j))).unit

theorem blockTransport_eq :
    blockTransport E j = reindex (listOrder Z) (listOrder Z)
      (fromBlocks 1 0 0 (LinearMap.toMatrix' (scalarTransport E j).toLinearMap)) := rfl

theorem blockTransport_inv :
    (blockTransport E j)⁻¹ = reindex (listOrder Z) (listOrder Z)
      (fromBlocks 1 0 0 (LinearMap.toMatrix' (scalarTransport E j).symm.toLinearMap)) := by
  rw [blockTransport, blockMatrix_inv, equivBlock_inv]
  simp only [identityBlock, inv_one]

/-- The scalar cost also controls both matrices of the full change of basis. -/
theorem blockTransport_entry_le {C : ℝ} (hC : 1 ≤ C)
    (bounds : ∀ l a, ‖scalarTransport E j (Pi.single a 1) l‖ ≤ C ∧
      ‖(scalarTransport E j).symm (Pi.single a 1) l‖ ≤ C) (i l : L) :
    ‖blockTransport E j i l‖ ≤ C ∧ ‖(blockTransport E j)⁻¹ i l‖ ≤ C :=
  (FlagMatrix.cost_le_iff _ C).mp
    (blockMatrix_cost Z (identityBlock W.α) (equivBlock (scalarTransport E j))
      (zero_le_one.trans hC) (identityBlock_bounded hC) (equivBlock_bounded bounds)) i l

/-- The original moving coordinates are unchanged on every display vector. -/
theorem blockTransport_mulVec (v : W.α ⊕ LongScalar Z → ℂ) :
    blockTransport E j *ᵥ (v ∘ (listOrder Z).symm) =
      Sum.elim (v ∘ Sum.inl) (scalarTransport E j (v ∘ Sum.inr)) ∘ (listOrder Z).symm := by
  have hv : (v ∘ (listOrder Z).symm) ∘ (listOrder Z) = v := by
    funext i
    simp
  rw [blockTransport_eq, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, hv,
    fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap]

variable {b : CentralBand}

set_option maxHeartbeats 400000 in
/-- On the graph, the correction uses the coefficient copy and does not
depend on either the moving polynomial or the forgotten vector. -/
theorem blockTransport_vector (a : WireSide W h d R b) (w : ℕ)
    (z : a.source.forgotten.α → ℂ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (i : I.α → ℂ) (t : ℂ) (x n : X.α → ℂ) (o : O.α → ℂ) :
    blockTransport E j *ᵥ (a.presentation I X O w).vector z P D i t x n o =
      (a.presentation I X O w).vector z P D i t x n
        (o + polynomialCorrection E j (Param.mk 0 D i t x n o)) := by
  rw [a.vector_eq, a.vector_eq, blockTransport_mulVec]
  change Sum.elim (a.basis.movingVector z P D)
    (scalarTransport E j (scalarVector (W := W) D i t x n o)) ∘ (listOrder Z).symm = _
  rw [scalarTransport_vector]

variable {E j} {a : WireSide W h d R b} {Q : BlockBases Z}

set_option maxHeartbeats 400000 in
/-- The entire active tape is the preimage of the active moving tape
paired with the dormant scalar tape. This also holds off the graph. -/
theorem BlockBases.Readings.blockTransport_iff (q : Q.Readings a E) (j : Fin R)
    (full : ∀ k D i t x n o, scalarVector (W := W) D i t x n o ∈ Q.scalar.tape k ↔
      polynomialShear E j (Param.mk 0 D i t x n o) ∈ dormantBox E k)
    (k : ℤ) (v : L → ℂ) :
    v ∈ Q.first.tape k ↔
      blockTransport E j *ᵥ v ∈ (blockMatrix Z Q.moving Q.dormantScalar).tape k := by
  obtain ⟨u, rfl⟩ : ∃ u : W.α ⊕ LongScalar Z → ℂ, v = u ∘ (listOrder Z).symm :=
    ⟨v ∘ listOrder Z, by funext i; simp⟩
  rw [BlockBases.first, FlagMatrix.mem_iff, blockMatrix_passes, blockTransport_mulVec,
    FlagMatrix.mem_iff, blockMatrix_passes]
  exact and_congr Iff.rfl (q.scalarTransport_iff j full k (u ∘ Sum.inr))

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
