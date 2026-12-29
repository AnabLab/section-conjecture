import SectionConjecture.LogBound.TorusCharts.SeparatedCentre
import SectionConjecture.LogBound.MarkedCharts.StationaryHall
import SectionConjecture.LogBound.CurveAnchor.FamilyAnchors

set_option autoImplicit false
noncomputable section

open SAV OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

namespace SectionConjecture.LogBound.TorusCharts
open AV Vertical Vertical.Family Division MvPolynomial MarkedCharts

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  {G : AbVar k} {n : ℕ} {V : Family G n}

/-- Retain the given finite list of regular functions on the chart.
The occupied scalar open, with all coordinates in their original order,
descends to one marked number-field chart. The initial logarithms are chosen
on the original mark before shrinking to a single Kummer anchor chart. -/
theorem ScalarOpen.family_anchors_with (U : ScalarOpen V) {T : V.B k} (o : U.At T)
    (σ : k →+* ℂ) (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀]
    (s : Set (Localization.Away U.h)) (hs : s.Finite) :
    let f := eval₂Hom (algebraMap k (Localization.Away U.h))
      (fun j => ((U.atCentre o).y j).val)
    ∃ (A : RationalChart f) (_ : F₀ ≤ A.F) (H : Hall) (e : H.A ≃+* A.R),
      s ⊆ Set.range A.incl ∧ H.E = A.field σ ∧
      (∀ c : H.E, ∃ t : k, σ t = (c : ℂ) ∧
        A.incl (e (algebraMap H.E H.A c)) = algebraMap k (Localization.Away U.h) t) ∧
      (∀ x : H.A, H.eval H.zero x = σ ((U.atCentre o).centre (A.incl (e x)))) ∧
      ∃ (y : Fin (n + (model G).dim) → H.Aˣ) (hy : ∀ j, y j ≠ 1) (hi : Complex.I ∈ H.E),
        (∀ j, e (y j) = A.chart (X j)) ∧
        (∀ j, A.incl (e (y j)) = ((U.atCentre o).y j).val) ∧
        ∀ (a : Fin (n + (model G).dim) → ℂ)
          (ha : ∀ j, Complex.exp (a j) = H.eval H.zero (y j)),
          KummerPanel.FamilyAnchors y hy hi a ha := by
  let R := Localization.Away U.h
  let Y := (U.atCentre o).y
  have hne : U.h ≠ 0 := fun h => o.regular (by rw [h, map_zero])
  have := U.domain o
  let : IsDomain R := IsLocalization.Away.isDomain _ hne
  intro f
  -- Keep the complex square root in the same chosen embedding.
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < 2 by decide)
  obtain ⟨u, hu⟩ : ∃ u : k, σ u = Complex.I := by
    have he : σ w ^ 2 = Complex.I ^ 2 := by
      rw [← map_pow, hw, map_neg, map_one, Complex.I_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · exact ⟨w, h⟩
    · exact ⟨-w, by rw [map_neg, h, neg_neg]⟩
  let F := IntermediateField.adjoin ℚ ({u} : Set k) ⊔ F₀
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({u} : Set k)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_sup _ _
  let invs := fun j => ((Y j).inv : R)
  obtain ⟨A, hf, hv⟩ := exists_rationalChart_over F f (U.atCentre_etale o)
    (s ∪ Set.range invs) (hs.union (Set.finite_range _))
  have hi : Complex.I ∈ A.field σ :=
    ⟨u, hf (le_sup_left (b := F₀) (IntermediateField.mem_adjoin_simple_self ℚ u)), hu⟩
  have hcoord (j) : A.incl (A.chart (X j)) = (Y j).val := by
    rw [A.coord]
    exact eval₂Hom_X' _ _ _
  choose v he using fun j => hv (Or.inr (Set.mem_range_self (f := invs) j))
  have hunit (j) : A.chart (X j) * v j = 1 := by
    apply A.inj
    rw [map_mul, hcoord, he, map_one]
    exact (Y j).val_inv
  let y := fun j => Units.mkOfMulEqOne (A.chart (X j)) (v j) (hunit j)
  have hy (j) : y j ≠ 1 := by
    intro h
    have h' : A.chart (X j) = 1 := congrArg Units.val h
    have hmap : (algebraMap _ R) (U.z j) = 1 := by
      rw [← U.atCentre_unit o, ← hcoord j, h', map_one]
    exact U.coordinate_ne_one o j (IsLocalization.injective R
      (powers_le_nonZeroDivisors_of_noZeroDivisors hne) (by rw [hmap, map_one]))
  let χ := (U.atCentre o).centre.toRingHom
  have hχ (t : k) : χ (f (MvPolynomial.C t)) = t := by
    have hC : f (MvPolynomial.C t) = algebraMap k R t := eval₂Hom_C _ _ _
    exact (congrArg χ hC).trans ((U.atCentre o).centre.commutes t)
  let H := A.stationary σ χ hχ
  refine ⟨A, le_trans le_sup_right hf, H, RingEquiv.refl A.R,
    fun _ hx => hv (Or.inl hx), rfl, ?_, ?_,
    y, hy, hi, fun _ => rfl, hcoord, KummerPanel.family_anchors (H := H) y hy hi⟩
  · intro c
    let e := IntermediateField.equivMap A.F σ.toRatAlgHom
    refine ⟨e.symm c, congrArg Subtype.val (e.apply_symm_apply c), ?_⟩
    let := A.param
    change A.incl (algebraMap (MvPolynomial (Fin (n + (model G).dim)) A.F) A.R
      (MvPolynomial.C (e.symm c))) = _
    rw [A.incl_algebraMap, map_C]
    exact eval₂Hom_C _ _ _
  · intro x
    rw [Hall.eval, Hall.loc_zero]
    rfl

/-- The occupied scalar open, with all coordinates in their original order,
descends to one marked number-field chart. The initial logarithms are chosen
on the original mark before shrinking to a single Kummer anchor chart. -/
theorem ScalarOpen.family_anchors (U : ScalarOpen V) {T : V.B k} (o : U.At T)
    (σ : k →+* ℂ) (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀] :
    let f := eval₂Hom (algebraMap k (Localization.Away U.h))
      (fun j => ((U.atCentre o).y j).val)
    ∃ (A : RationalChart f) (_ : F₀ ≤ A.F) (H : Hall) (e : H.A ≃+* A.R),
      H.E = A.field σ ∧
      (∀ c : H.E, ∃ t : k, σ t = (c : ℂ) ∧
        A.incl (e (algebraMap H.E H.A c)) = algebraMap k (Localization.Away U.h) t) ∧
      (∀ x : H.A, H.eval H.zero x = σ ((U.atCentre o).centre (A.incl (e x)))) ∧
      ∃ (y : Fin (n + (model G).dim) → H.Aˣ) (hy : ∀ j, y j ≠ 1) (hi : Complex.I ∈ H.E),
        (∀ j, e (y j) = A.chart (X j)) ∧
        (∀ j, A.incl (e (y j)) = ((U.atCentre o).y j).val) ∧
        ∀ (a : Fin (n + (model G).dim) → ℂ)
          (ha : ∀ j, Complex.exp (a j) = H.eval H.zero (y j)),
          KummerPanel.FamilyAnchors y hy hi a ha := by
  intro f
  obtain ⟨A, i, H, e, _, h⟩ := U.family_anchors_with o σ F₀ ∅ Set.finite_empty
  exact ⟨A, i, H, e, h⟩

end SectionConjecture.LogBound.TorusCharts
