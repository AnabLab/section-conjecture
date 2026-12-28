import SectionConjecture.LogBound.JointPlan.Centres.PolynomialShear

/-!
# Output correction on the entire long scalar list

TrRank 325–340. The duplicate coefficients are independent of the moving
block. Adding the prescribed polynomial correction to the output identifies
the active scalar tape with the dormant one, at every level and on all
vectors. Subtracting it lifts the dormant columns to the active list.
-/

set_option autoImplicit false
set_option Elab.async false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.WireSide

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open FlagInterpolation MarkedWires Restriction MeasuredFlags Equations.Jet
open scoped Alphabet

variable {W I X O : FI} {h d R : ℕ}

/-- The output summand of the long scalar list. -/
def scalarPure : (O.α → ℂ) →ₗ[ℂ] (LongScalar (systems W h d R I X O) → ℂ) where
  toFun o := scalarVector (W := W) 0 0 0 0 0 o
  map_add' o o' := by
    funext l
    rcases l with ((l | l) | ⟨⟩ | l | l | l)
    all_goals first | rfl | exact (zero_add (0 : ℂ)).symm
  map_smul' t o := by
    funext l
    rcases l with ((l | l) | ⟨⟩ | l | l | l)
    all_goals first | rfl | exact (smul_zero t : t • (0 : ℂ) = 0).symm

theorem scalarIn_pure (o : O.α → ℂ) :
    scalarIn (W := W) (I := I) (X := X) (O := O) (h := h) (d := d) (R := R)
      (scalarPure o) = Param.pure o := rfl

/-- Every scalar vector decomposes without any constraint on the copy of D. -/
theorem exists_scalarVector (v : LongScalar (systems W h d R I X O) → ℂ) :
    ∃ D i t x n o, v = scalarVector (W := W) D i t x n o := by
  refine ⟨fun l => v (.inl (.inl l)), fun l => v (.inl (.inr l)), v (.inr (.inl ())),
    fun l => v (.inr (.inr (.inl l))), fun l => v (.inr (.inr (.inr (.inl l)))),
    fun l => v (.inr (.inr (.inr (.inr l)))), ?_⟩
  funext l
  rcases l with ((l | l) | ⟨⟩ | l | l | l) <;> rfl

variable {H : Ranks.Hodge h d R} {A : HodgeData (systems W h d R I X O).shape H}
  {arc : Bool} {p : Location A arc} (E : Extension p) (j : Fin R)

private def scalarDelta : (LongScalar (systems W h d R I X O) → ℂ) →ₗ[ℂ] (LongScalar (systems W h d R I X O) → ℂ) :=
  scalarPure ∘ₗ polynomialCorrection E j ∘ₗ scalarIn

private theorem scalarDelta_sq (v : LongScalar (systems W h d R I X O) → ℂ) :
    scalarDelta E j (scalarDelta E j v) = 0 := by
  simp only [scalarDelta, LinearMap.comp_apply, scalarIn_pure]
  rw [polynomialCorrection_pure E j, map_zero]

/-- The active-to-dormant change of basis, acting on the scalar block alone. -/
def scalarTransport : (LongScalar (systems W h d R I X O) → ℂ) ≃ₗ[ℂ] (LongScalar (systems W h d R I X O) → ℂ) where
  toFun v := v + scalarDelta E j v
  invFun v := v - scalarDelta E j v
  left_inv v := by
    change v + scalarDelta E j v - scalarDelta E j (v + scalarDelta E j v) = v
    rw [map_add, scalarDelta_sq, add_zero, add_sub_cancel_right]
  right_inv v := by
    change v - scalarDelta E j v + scalarDelta E j (v - scalarDelta E j v) = v
    rw [map_sub, scalarDelta_sq, sub_zero, sub_add_cancel]
  map_add' v w := by
    simp only [map_add]
    abel
  map_smul' a v := by simp only [map_smul, RingHom.id_apply, smul_add]

theorem scalarTransport_apply (v : LongScalar (systems W h d R I X O) → ℂ) :
    scalarTransport E j v = v + scalarPure (polynomialCorrection E j (scalarIn v)) := rfl

theorem scalarTransport_symm_apply (v : LongScalar (systems W h d R I X O) → ℂ) :
    (scalarTransport E j).symm v = v - scalarPure (polynomialCorrection E j (scalarIn v)) := rfl

theorem scalarIn_transport (v : LongScalar (systems W h d R I X O) → ℂ) :
    scalarIn (scalarTransport E j v) = polynomialShear E j (scalarIn v) := by
  rw [scalarTransport_apply, map_add, scalarIn_pure]
  rfl

section

variable (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ) (x n : X.α → ℂ) (o : O.α → ℂ)

theorem scalarTransport_vector :
    scalarTransport E j (scalarVector (W := W) D i t x n o) =
      scalarVector (W := W) D i t x n (o + polynomialCorrection E j (Param.mk 0 D i t x n o)) := by
  apply scalarIn_injective
  rw [scalarIn_transport, scalarIn_vector, scalarIn_vector, polynomialShear, Param.outputShear_mk]

theorem scalarTransport_symm_vector :
    (scalarTransport E j).symm (scalarVector (W := W) D i t x n o) =
      scalarVector (W := W) D i t x n (o - polynomialCorrection E j (Param.mk 0 D i t x n o)) := by
  rw [scalarTransport_symm_apply, sub_eq_iff_eq_add]
  apply scalarIn_injective
  rw [map_add, scalarIn_pure, scalarIn_vector, scalarIn_vector]
  let u := polynomialCorrection E j (Param.mk 0 D i t x n o)
  change Param.mk (S := (systems W h d R I X O).shape) 0 D i t x n o =
    Param.mk 0 D i t x n (o - u) + Param.mk 0 0 0 0 0 0 u
  rw [Param.mk_add]
  simp

end

variable {E j} {b : CentralBand} {a : WireSide W h d R b} {Q : BlockBases (systems W h d R I X O)}

set_option maxHeartbeats 400000 in
/-- The prescribed extension of the reading to the entire scalar block identifies
the two tapes. No moving lift or matching of the two copies is needed. -/
theorem BlockBases.Readings.scalarTransport_iff (q : Q.Readings a E) (j : Fin R)
    (full : ∀ (k : ℤ) (D : Coeff h d R → ℂ) (i : I.α → ℂ) (t : ℂ)
      (x n : X.α → ℂ) (o : O.α → ℂ), scalarVector (W := W) (h := h) (d := d) (R := R)
        (I := I) (X := X) (O := O) D i t x n o ∈ Q.scalar.tape k ↔
      polynomialShear E j (Param.mk 0 D i t x n o) ∈ dormantBox E k)
    (k : ℤ) (v : LongScalar (systems W h d R I X O) → ℂ) :
    v ∈ Q.scalar.tape k ↔ scalarTransport E j v ∈ Q.dormantScalar.tape k := by
  obtain ⟨D, i, t, x, n, o, hv⟩ := exists_scalarVector (W := W) (I := I) (X := X) (O := O) (h := h) (d := d) (R := R) v
  rw [hv]
  refine (full k D i t x n o).trans ?_
  rw [scalarTransport_vector E j, q.dormantScalar, polynomialShear, Param.outputShear_mk]
  refine (mem_dormantBox E k _).trans ?_
  exact ⟨fun h => h.2, fun h => ⟨Submodule.zero_mem _, h⟩⟩

end SectionConjecture.LogBound.JointPlan.Centres.WireSide
