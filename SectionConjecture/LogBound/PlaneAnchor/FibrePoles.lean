import SectionConjecture.LogBound.PlaneAnchor.PoleDivisor
import SectionConjecture.LogBound.PlaneAnchor.PoleRank
import SectionConjecture.LogBound.PlaneAnchor.PoleValues

/-! # Counting geometric zeros of the denominator

The opposite chart is finite free over the polynomial ring. Its rank is
bounded by the number of poles, by reduction modulo the chart parameter
after passage to the chosen complex fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Polynomial

variable {K : Type} [Field K] {V : SchFT K} {σ : K →+* ℂ}
    {P Q : V.ratPt} {n : ℕ} {J : JoiningSection V P Q n} [Fintype J.ι]
    {c d : (Fin n → J.ι) → K}
    (hX : (J.L ^ n).Generates (J.axisPair c d))
    {D : SchFT ℂ} (a : SFT.Cart (Sp.map σ) D V)

local instance fibreFintype : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

/-- Test the rank on the actual complex fibre of the second chart. -/
theorem axis_rank_bound (hv : RowSelection.Vertical (J.baseChange a) (σ ∘ c) (σ ∘ d))
    (aff : IsAffineOpen (J.axisOpen d))
    [ft : Fintype {x : D.ratPt // x.val.eval ((J.baseChange a).planeSection (σ ∘ c)) = 0}] :
    let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
    ∀ [Module.Finite K[X] (J.axisRing d)] [Module.Free K[X] (J.axisRing d)],
      Module.finrank K[X] (J.axisRing d) ≤
        Fintype.card {x : D.ratPt // x.val.eval ((J.baseChange a).planeSection (σ ∘ c)) = 0} := by
  intro alg fin free
  have h := axis_pole_divisor hX a hv aff
  let U := J.axisOpen d
  let W := a.hom ⁻¹ᵁ U
  let β : ℂ →+* Γ(D.X, W) := (D.π.appLE ⊤ W le_top).hom.comp Sp.global.toRingHom
  let τ := (a.hom.app U).hom
  let I := {x : D.ratPt // x.val.eval ((J.baseChange a).planeSection (σ ∘ c)) = 0}
  let v (i : I) := i.val.val.evalOs.comp
    (D.X.germOs W i.val.val.support (h.1 i.val i.property))
  refine pole_rank (A := J.axisRing d) σ β τ ?_ v ?_ ?_
  · refine (QC.isPushoutSp a.pb aff).of_iso (Iso.refl _) (Iso.refl _)
      (V.X.secEquiv U).toCommRingCatIso.symm (D.X.secEquiv W).toCommRingCatIso.symm
      (by simp) ?_ ?_ ?_
    · apply ConcreteCategory.hom_ext
      intro t
      change (V.X.secEquiv U).symm (V.π.spSec U t) = axisAlgebraMap (reverse_axis hX) (C t)
      rw [Scheme.Hom.spSec_eq, RingEquiv.symm_apply_apply, axisAlgebraMap_C]
    · apply ConcreteCategory.hom_ext
      intro t
      change (D.X.secEquiv W).symm (D.π.spSec W t) = β t
      rw [Scheme.Hom.spSec_eq, RingEquiv.symm_apply_apply]
      rfl
    · apply ConcreteCategory.hom_ext
      intro s
      obtain ⟨t, rfl⟩ := (V.X.secEquiv U).surjective s
      change (D.X.secEquiv W).symm (a.hom.map𝒪.app U (V.X.secEquiv U t)) =
        τ ((V.X.secEquiv U).symm (V.X.secEquiv U t))
      rw [← a.hom.secEquiv_app, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  · intro i t
    exact chart_constant (V := D) (σ := RingHom.id ℂ) i.val (h.1 i.val i.property) t
  · intro b hb
    exact h.2 b fun x _ hx => hb ⟨x, hx⟩

/-- The equation of the union with the line has simple roots at infinity.
The opposite equation divides a characteristic polynomial, so its degree
is at most the module rank, hence at most the number of distinct poles. -/
theorem axis_separable [Smooth V.π] [IsProjective V.π] [IrreducibleSpace V.X]
    (hd : ∀ z, V.π.rdim z = 1) (hn : 0 < n)
    (hv : RowSelection.Vertical (J.baseChange a) (σ ∘ c) (σ ∘ d))
    {G : K[X][X]} (hg : G.Monic)
    (hk : let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
          ∀ f, aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) f = 0 ↔ G ∣ f) :
    let f := X * G.map (evalRingHom 0)
    f.Separable ∧ IsUnit (AdjoinRoot.mk f (derivative f)) := by
  let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
  obtain ⟨aff, _, _, _, fin, free⟩ := axisChart_finite_free (reverse_axis hX) hd hn
  let ft : Fintype {x : D.ratPt // x.val.eval ((J.baseChange a).planeSection (σ ∘ c)) = 0} :=
    (finite_denominator_zero hv.denominator
      (fun z => (a.rdim_π z).trans (hd _))).fintype
  refine separable_infinity_of_card (ft := ft) hX a hv hg ((hk G).mpr dvd_rfl) ?_
  refine le_trans ?_ (axis_rank_bound (ft := ft) hX a hv aff)
  let y := axisOrdinate (plane_of_axis (reverse_axis hX))
  let L := Algebra.lmul K[X] (J.axisRing d) y
  rw [← LinearMap.charpoly_natDegree L]
  exact hg.natDegree_le_of_dvd (LinearMap.charpoly_monic L).ne_zero
    ((hk _).mp (Algebra.aeval_self_charpoly_lmul y))

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
