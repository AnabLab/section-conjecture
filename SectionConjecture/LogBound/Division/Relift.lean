import SectionConjecture.LogBound.Division.Realize

/-!
# The divided tuple in (12.5) and the pullback (12.6)

The actual local tuple and the algebraic centres use the same
division formula. The sign in (12.5) is opposite to the correction
in (12.6) since we solve for the source Lie coordinate.
-/

open SAV MvPolynomial

namespace SectionConjecture.LogBound.Division

open AV Vertical Vertical.Family

noncomputable section

namespace Tuple

variable {k L : Type} [Field k] [Field L] [Algebra k L]
  {G : AbVar k} {O : OriginChart G} {ρ : Type} {n : ℕ}
  {V : Family G n} (s : V.Normalized O) (D : ℕ)
  (y : Tuple O ρ n L) (q : O.R →ₐ[k] L)

/-- Section discrepancy with the sign for (12.5). -/
def discrepancy : Fin n → L :=
  s.values (D • V.map q s.val - V.map y.q s.val)

/-- The actual divided tuple, with no additional choice of a lift
in the vertical direction. -/
def divide : Tuple O ρ n L where
  q := q
  z i := y.z i / D
  v i := (y.v i + y.discrepancy s D q i) / D

variable {D}

/-- The discrepancy lies in the vector kernel. -/
theorem discrepancy_eq (hq : D • O.toChart.point q = O.toChart.point y.q) :
    V.ι L (y.discrepancy s D q) = D • V.map q s.val - V.map y.q s.val := by
  have h : V.π L (D • V.map q s.val - V.map y.q s.val) = 0 := by
    rw [map_sub, map_nsmul, s.at_point, s.at_point, hq, sub_self]
  obtain ⟨w, hw⟩ := (V.kernel _).mp h
  rw [discrepancy, ← hw, s.on_kernel]

/-- Direct verification of (12.6) at the tuple (12.5). -/
theorem maps_divide (hd : (D : L) ≠ 0) (hq : D • O.toChart.point q = O.toChart.point y.q) :
    Maps s D (y.divide s D q) y := by
  refine ⟨hq, ?_, ?_⟩
  · funext j
    rw [Pi.smul_apply, nsmul_eq_mul]
    exact mul_div_cancel₀ _ hd
  · have he : D • (y.divide s D q).v = y.v + y.discrepancy s D q := by
      funext i
      rw [Pi.smul_apply, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hd
    rw [he, sub_add_cancel_left, map_neg, discrepancy_eq s y q hq, neg_sub]
    rfl

end Tuple

end
end SectionConjecture.LogBound.Division
