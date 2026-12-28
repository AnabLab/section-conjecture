import SectionConjecture.LogBound.JointPlan.Centres.AdaptedTransport
import SectionConjecture.LogBound.JointPlan.Centres.BlockTransport

/-!
# Pull back the preliminary restrictions before imposing zero output

The independent correction on the scalar copy fixes the forgotten
kernel. Every preliminary restriction still contains the whole output
fibre. The same input columns therefore work for all restrictions
after pulling back the split basis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags Equations.Jet Matrix
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ}

variable {H : Ranks.Hodge h d R} {A : HodgeData (systems W h d R I X O).shape H} {arc : Bool}
  {p : Location A arc} (E : Extension p) (j : Fin R)

/-- The original moving coordinates are unchanged on every display vector. -/
theorem inv_blockTransport_mulVec (v : W.α ⊕ LongScalar (systems W h d R I X O) → ℂ) :
    (blockTransport E j)⁻¹ *ᵥ (v ∘ (listOrder (systems W h d R I X O)).symm) =
      Sum.elim (v ∘ Sum.inl) ((scalarTransport E j).symm (v ∘ Sum.inr)) ∘ (listOrder (systems W h d R I X O)).symm := by
  have hv : (v ∘ (listOrder (systems W h d R I X O)).symm) ∘ (listOrder (systems W h d R I X O)) = v := by
    funext i
    simp
  rw [blockTransport_inv, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, hv,
    fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap]

variable {b : CentralBand}

set_option maxHeartbeats 400000 in
/-- On the graph, the correction uses the coefficient copy and does not
depend on either the moving polynomial or the forgotten vector. -/
theorem inv_blockTransport_vector (a : WireSide W h d R b) (w : ℕ)
    (z : a.source.forgotten.α → ℂ) (P : Request h d → ℂ) (D : Coeff h d R → ℂ)
    (i : I.α → ℂ) (t : ℂ) (x n : X.α → ℂ) (o : O.α → ℂ) :
    (blockTransport E j)⁻¹ *ᵥ (a.presentation I X O w).vector z P D i t x n o =
      (a.presentation I X O w).vector z P D i t x n
        (o - polynomialCorrection E j (Param.mk 0 D i t x n o)) := by
  rw [a.vector_eq, a.vector_eq, inv_blockTransport_mulVec]
  change Sum.elim (a.basis.movingVector z P D)
    ((scalarTransport E j).symm (scalarVector (W := W) D i t x n o)) ∘ (listOrder (systems W h d R I X O)).symm = _
  rw [scalarTransport_symm_vector]

variable {E j} {a : WireSide W h d R b} {Q : BlockBases (systems W h d R I X O)}

set_option maxHeartbeats 400000 in
theorem BlockBases.Readings.active_simultaneous (q : Q.Readings a E) (j : Fin R)
    (full : ∀ (k : ℤ) (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ)
      (x n : X.α → ℂ) (o : O.α → ℂ), scalarVector (W := W) (h := h) (d := d) (R := R)
        (I := I) (X := X) (O := O) D i t x n o ∈ Q.scalar.tape k ↔
      polynomialShear E j (Param.mk 0 D i t x n o) ∈ dormantBox E k)
    (w : ℕ) {B C : ℝ} (hC : 1 ≤ C)
    (bounds : ∀ l u, ‖scalarTransport E j (Pi.single u 1) l‖ ≤ C ∧
      ‖(scalarTransport E j).symm (Pi.single u 1) l‖ ≤ C)
    (split : Simultaneous (a.presentation I X O w) arc
      (blockMatrix (systems W h d R I X O) Q.moving Q.dormantScalar).tape B) :
    Simultaneous (a.presentation I X O w) arc Q.first.tape (Fintype.card (ListIndex (systems W h d R I X O).shape) * (C * B)) := by
  have hu := (blockTransport E j).isUnit_iff_isUnit_det.mp (blockTransport_unit E j)
  refine split.transport (blockTransport E j) (blockTransport_unit E j)
    (blockTransport_entry_le E j hC bounds) (q.blockTransport_iff j full) ?_ ?_
  · intro v
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨z, ?_⟩
      rw [blockTransport_vector, show polynomialCorrection E j (Param.mk 0 0 0 0 0 0 0) = 0
        from polynomialCorrection_pure E j 0, add_zero]
    · rintro ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have he := congrArg (fun u => (blockTransport E j)⁻¹ *ᵥ u) hz
      dsimp only at he
      rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, inv_blockTransport_vector,
        show polynomialCorrection E j (Param.mk 0 0 0 0 0 0 0) = 0
          from polynomialCorrection_pure E j 0, sub_zero] at he
      exact he
  · intro mode ki kt kx kn v
    constructor
    · rintro ⟨z, P, D, i, t, x, n, o, rfl, h⟩
      exact ⟨z, P, D, i, t, x, n, _, blockTransport_vector E j a w z P D i t x n o, h⟩
    · rintro ⟨z, P, D, i, t, x, n, o, hv, h⟩
      have he := congrArg (fun u => (blockTransport E j)⁻¹ *ᵥ u) hv
      dsimp only at he
      rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, inv_blockTransport_vector] at he
      exact ⟨z, P, D, i, t, x, n, _, he, h⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
