import SectionConjecture.LogBound.PlaneAnchor.NodeSpecialization
import SectionConjecture.LogBound.PlaneAnchor.BranchJet

/-! # The translated plane equation in the local rings of the normalization

Translate only after applying the chosen complex embedding. This keeps the
polynomial on the finite free chart over its original field, even when the
two coordinates of the node do not belong to that field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

open AlgebraicGeometry Polynomial

variable {K : Type} [Field K]

/-- The node is at the origin in the new coordinates. The outer variable
is the ordinate, so the vertical test specializes the inner variable. -/
def centered (σ : K →+* ℂ) (r s : ℂ) (F : K[X][X]) : ℂ[X][X] :=
  (F.map (eval₂RingHom (C.comp σ) (X + C r))).comp (X + C (C s))

theorem centered_eval {A : Type} [CommRing A] (σ : K →+* ℂ) (r s : ℂ) (F : K[X][X])
    (φ : ℂ →+* A) (x y : A) :
    (centered σ r s F).eval₂ (eval₂RingHom φ x) y =
      F.eval₂ (eval₂RingHom (φ.comp σ) (x + φ r)) (y + φ s) := by
  rw [centered, eval₂_comp, eval₂_map, eval₂_add, eval₂_X, eval₂_C,
    coe_eval₂RingHom, eval₂_C]
  have eq : (eval₂RingHom φ x).comp (eval₂RingHom (C.comp σ) (X + C r)) =
      eval₂RingHom (φ.comp σ) (x + φ r) := by
    apply Polynomial.ringHom_ext
    · intro t
      simp
    · simp
  rw [eq]

/-- Translation in the analytic line-jet test uses the very same polynomial. -/
theorem centered_planeEval (σ : K →+* ℂ) (r s : ℂ) (F : K[X][X]) (z : ℂ × ℂ) :
    F.eval₂ (eval₂RingHom σ ((r, s) + z).1) ((r, s) + z).2 =
      Node.planeEval (centered σ r s F) z := by
  change _ = (centered σ r s F).eval₂ (eval₂RingHom (RingHom.id ℂ) z.1) z.2
  rw [centered_eval]
  simp [add_comm]

/-- A joining node lies on the horizontal branch, over the full polynomial
ring of that branch. -/
theorem centered_line (σ : K →+* ℂ) (r : ℂ) (H : K[X][X]) :
    (centered σ r 0 (X * H)).eval₂ (eval₂RingHom C X) 0 = 0 := by
  rw [centered_eval, map_zero, zero_add, eval₂_mul, eval₂_X, zero_mul]

variable {V : SchFT K} {P Q : V.ratPt} {n : ℕ} {J : JoiningSection V P Q n}
  [Fintype J.ι] {c d : (Fin n → J.ι) → K}
  (hX : (J.L ^ n).Generates (J.axisPair c d))
  (hP : (J.L ^ n).Generates (J.planeTriple c d))
  {D : SchFT ℂ} {σ : K →+* ℂ} (a : SFT.Cart (Sp.map σ) D V)

local instance nodeGermFintype : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

/-- Pull the original finite chart to the complex germ, including the scalars. -/
theorem germ_base (z : D.X) (hz : z ∈ a.hom ⁻¹ᵁ J.axisOpen c) :
    ((D.X.germOs _ z hz).comp (a.hom.app _).hom).comp (axisAlgebraMap hX) =
      eval₂RingHom (((D.π.pt (D.X.ptOs z)).toRingHom).comp σ)
        ((J.baseChange a).movingRatio (σ ∘ c) (σ ∘ d) z) := by
  apply Polynomial.ringHom_ext
  · intro t
    simp only [RingHom.comp_apply, axisAlgebraMap_C, coe_eval₂RingHom, eval₂_C]
    erw [← a.hom.mapOs_germOs, germ_scalar, ← Scheme.Hom.rawMap_apply,
      ← Scheme.Hom.comp_spCoord, a.over, Scheme.Hom.spCoord_comp_map, Scheme.Hom.spCoord_apply]
  · rw [RingHom.comp_apply, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
    exact germ_axis hX a z hz

/-- At every point of the moving chart, the translated coordinates satisfy
the translated joined equation in the whole local ring. -/
theorem centered_germ (r s : ℂ) (z : D.X) (hz : z ∈ (J.baseChange a).movingChart (σ ∘ c)) :
    let := (axisAlgebraMap hX).toAlgebra
    ∀ [Module.Finite K[X] (J.axisRing c)] [Module.Free K[X] (J.axisRing c)],
    let H := (Algebra.lmul K[X] (J.axisRing c) (axisOrdinate hP)).charpoly
    let φ := (D.π.pt (D.X.ptOs z)).toRingHom
    let x := (J.baseChange a).movingRatio (σ ∘ c) (σ ∘ d) z - D.π.spCoord r z
    let y := (J.baseChange a).ordinate (σ ∘ c) z - D.π.spCoord s z
    (centered σ r s (X * H)).eval₂ (eval₂RingHom φ x) y = 0 := by
  intro alg fin free H φ x y
  have hz' := (chart_iff a J c z).mpr hz
  let τ := (D.X.germOs _ z hz').comp (a.hom.app _).hom
  have base : τ.comp (axisAlgebraMap hX) = _ := germ_base hX a z hz'
  have ord : τ (axisOrdinate hP) = _ := germ_ordinate hP a z hz'
  have ch : (X * H).eval₂ (axisAlgebraMap hX) (axisOrdinate hP) = 0 := by
    rw [eval₂_mul]
    exact mul_eq_zero_of_right _ (Algebra.aeval_self_charpoly_lmul (axisOrdinate hP))
  rw [centered_eval]
  simp only [x, y, φ, Scheme.Hom.spCoord_apply, sub_add_cancel]
  erw [← base, ← ord, ← Polynomial.hom_eval₂, ch, map_zero]

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes
