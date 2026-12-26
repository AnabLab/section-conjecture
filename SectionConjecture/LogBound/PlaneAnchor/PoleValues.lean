import SectionConjecture.LogBound.PlaneAnchor.PointedAxes
import SectionConjecture.LogBound.PlaneAnchor.PoleProduct

/-! # Reading the zeros on the chart opposite the joining projection

At a zero of the denominator s₁ the second chart reads z = s₀ / s₂.
This is reciprocal to the value used in the separation test.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Polynomial

variable {K : Type} [Field K] {V : SchFT K} {σ : K →+* ℂ}

/-- Constants in an affine chart read through the selected embedding. -/
theorem chart_constant (x : V.pt (Sp.pt σ)) {U : V.X.Opens} (hx : x.val.support ∈ U)
    (t : K) :
    x.val.evalOs (V.X.germOs U x.val.support hx (V.π.appLE ⊤ U le_top (Sp.global t))) = σ t := by
  have he : V.X.germOs U x.val.support hx (V.π.appLE ⊤ U le_top (Sp.global t)) =
      V.π.spCoord t x.val.support := by
    rw [Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ]
    exact (RingHom.congr_fun (Scheme.Hom.comp_germOs_appLE V.π
      (show U ≤ V.π ⁻¹ᵁ ⊤ from le_top) hx) (Sp.global t)).symm
  rw [he, ← x.val.eval_def, Scheme.Hom.eval_spCoord, x.property, Sp.toRingHom_pt]

variable {P Q : V.ratPt} {n : ℕ} {J : JoiningSection V P Q n} [Fintype J.ι]
    {c d : (Fin n → J.ι) → K}
    (hX : (J.L ^ n).Generates (J.axisPair c d))
    {D : SchFT ℂ} (a : SFT.Cart (Sp.map σ) D V)

local instance poleValuesFintype : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

/-- The polynomial at infinity vanishes at every pole, with the coordinates
chosen by the original plane triple. -/
theorem eval_at_pole (hv : RowSelection.Vertical (J.baseChange a) (σ ∘ c) (σ ∘ d))
    {G : K[X][X]}
    (hk : let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
          aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) G = 0)
    (x : D.ratPt) (hx : x.val.eval ((J.baseChange a).planeSection (σ ∘ c)) = 0) :
    ((G.map (evalRingHom 0)).map σ).IsRoot
      (x.val.eval (J.baseChange a).coord /
        x.val.eval ((J.baseChange a).planeSection (σ ∘ d))) := by
  let y := a.ratEquiv x
  have hc : y.val.eval (J.planeSection c) = 0 :=
    (J.baseChange_planeSection_eval c a x).trans
      (((J.baseChange a).planeSection_eval (σ ∘ c) x).symm.trans hx)
  have hd : y.val.eval (J.planeSection d) =
      x.val.eval ((J.baseChange a).planeSection (σ ∘ d)) :=
    (J.baseChange_planeSection_eval d a x).trans
      ((J.baseChange a).planeSection_eval (σ ∘ d) x).symm
  have mem : y.val.support ∈ J.axisOpen d :=
    (J.planeSection_regular d).mem_unitOpen.mpr
      ((isUnit_map_iff y.val.evalOs _).mp (isUnit_iff_ne_zero.mpr
        (show y.val.eval (J.planeSection d) ≠ 0 from hd.symm ▸ hv.centre x hx)))
  let v := y.val.evalOs.comp (V.X.germOs _ y.val.support mem)
  have hm : v.comp (axisAlgebraMap (reverse_axis hX)) = σ.comp (evalRingHom 0) := by
    apply Polynomial.ringHom_ext
    · intro t
      simp only [RingHom.comp_apply, axisAlgebraMap_C, coe_evalRingHom, eval_C]
      exact chart_constant y mem t
    · simp only [RingHom.comp_apply, v, germ_axisAlgebraMap_X, map_mul, coe_evalRingHom,
        eval_X, map_zero]
      exact mul_eq_zero_of_left hc _
  have hz : v (axisOrdinate (plane_of_axis (reverse_axis hX))) =
      x.val.eval (J.baseChange a).coord /
        x.val.eval ((J.baseChange a).planeSection (σ ∘ d)) := by
    rw [RingHom.comp_apply, germ_axisOrdinate, map_mul, J.baseChange_coord_eval, ← hd,
      div_eq_mul_inv, ← y.val.eval_rinv]
    rfl
  have he : G.eval₂ (axisAlgebraMap (reverse_axis hX))
      (axisOrdinate (plane_of_axis (reverse_axis hX))) = 0 := hk
  have h := congrArg v he
  rw [hom_eval₂, hm, hz, map_zero] at h
  rw [IsRoot.def, eval_map, eval₂_map]
  exact h

/-- Count the distinct nonzero poles on the chosen complex fibre. A lower
bound on their number suffices, since each gives a root of the monic
equation of the opposite chart at zero. -/
theorem separable_infinity_of_card
    (hv : RowSelection.Vertical (J.baseChange a) (σ ∘ c) (σ ∘ d))
    {G : K[X][X]} (hg : G.Monic)
    (hk : let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
          aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) G = 0)
    [ft : Fintype {x : D.ratPt // x.val.eval ((J.baseChange a).planeSection (σ ∘ c)) = 0}]
    (hcard : G.natDegree ≤
      Fintype.card {x : D.ratPt // x.val.eval ((J.baseChange a).planeSection (σ ∘ c)) = 0}) :
    let f := X * G.map (evalRingHom 0)
    f.Separable ∧ IsUnit (AdjoinRoot.mk f (derivative f)) := by
  let I := {x : D.ratPt // x.val.eval ((J.baseChange a).planeSection (σ ∘ c)) = 0}
  let z (x : I) := x.val.val.eval (J.baseChange a).coord /
    x.val.val.eval ((J.baseChange a).planeSection (σ ∘ d))
  have hinj : Function.Injective z := by
    intro x y h
    apply Subtype.ext
    by_contra hne
    apply hv.poles x.val y.val x.property y.property hne
    simpa only [z, inv_div] using congrArg Inv.inv h
  have hne (x : I) : z x ≠ 0 :=
    div_ne_zero (fun hz => hv.denominator.1 x.val hz x.property) (hv.centre x.val x.property)
  exact (pole_product σ (hg.map (evalRingHom 0)) hinj hne
    (fun x => eval_at_pole hX a hv hk x.val x.property)
    (natDegree_map_le.trans hcard)).2

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
