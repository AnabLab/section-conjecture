import SectionConjecture.LogBound.PlaneAnchor.EvalCharpoly
import SectionConjecture.LogBound.PlaneAnchor.GenericDegreeOne
import SectionConjecture.LogBound.PlaneAnchor.ModelImage
import SectionConjecture.LogBound.PlaneAnchor.PointedPencil
import SectionConjecture.LogBound.PlaneAnchor.SpecializedRank
import SectionConjecture.LogBound.PlaneAnchor.TangentDivisor
import SectionConjecture.LogBound.PlaneAnchor.VerticalPair

/-! # The vertical fibre at a labelled node

For the joined plane model of trperiod 1098–1102, specialize the original
chart equation by evaluating multiplication by the ordinate on the reduced
fibre. The two labelled branches are exactly the two factors with the
chosen ordinate, counting the extra horizontal line.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Polynomial

variable {K : Type} [Field K] {V : SchFT K} {P Q : V.ratPt} {n : ℕ}
    {J : JoiningSection V P Q n} [Fintype J.ι] {c d : (Fin n → J.ι) → K}
    (hX : (J.L ^ n).Generates (J.axisPair c d))
    (hP : (J.L ^ n).Generates (J.planeTriple c d))
    {D : SchFT ℂ} {σ : K →+* ℂ} (b : SFT.Cart (Sp.map σ) D V)

local instance nodeValueFintype : Fintype (J.baseChange b).ι := inferInstanceAs (Fintype J.ι)

/-- The parameter of a labelled fibre cuts out a reduced divisor. Its evaluations
therefore detect all the coefficients of a basis after specialization. -/
private theorem rank_at_node [Smooth V.π]
    (T : RowSelection.Tests (J.baseChange b) (σ ∘ c) (σ ∘ d))
    (Vt : RowSelection.Vertical (J.baseChange b) (σ ∘ c) (σ ∘ d))
    (aff : IsAffineOpen (J.axisOpen c))
    (e : Label (J.baseChange_plane_generates c d b hP))
    [Fintype (CurveFibre (J.baseChange_plane_generates c d b hP) e)] :
    let := (axisAlgebraMap hX).toAlgebra
    ∀ [Module.Finite K[X] (J.axisRing c)] [Module.Free K[X] (J.axisRing c)],
      Module.finrank K[X] (J.axisRing c) ≤
        Fintype.card (CurveFibre (J.baseChange_plane_generates c d b hP) e) := by
  intro alg fin free
  let g := J.baseChange_plane_generates c d b hP
  obtain ⟨I, hi⟩ := exists_cut g Vt e
  have := b.smooth_π
  have : AlgebraicGeometry.IsReduced I.subscheme :=
    reduced_of_tangent I _ hi.inside _ (parameter_regular g e) hi.stalk
      (tangent_on_cut g T Vt e hi)
  have : IsAffineHom b.hom :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) b.pb.flip (by infer_instance)
  let U := J.axisOpen c
  let W := b.hom ⁻¹ᵁ U
  let β : ℂ →+* Γ(D.X, W) := (D.π.appLE ⊤ W le_top).hom.comp Sp.global.toRingHom
  let τ := (b.hom.app U).hom
  have mem (x : CurveFibre g e) : x.val.val.support ∈ W :=
    (chart_iff b J c _).mpr x.property.1
  let v (x : CurveFibre g e) := x.val.val.evalOs.comp
    (D.X.germOs W x.val.val.support (mem x))
  refine rank_at_value (A := J.axisRing c) σ β τ ?_ (coords g e 0) v ?_ ?_
  · refine (QC.isPushoutSp b.pb aff).of_iso (Iso.refl _) (Iso.refl _)
      (V.X.secEquiv U).toCommRingCatIso.symm (D.X.secEquiv W).toCommRingCatIso.symm
      (by simp) ?_ ?_ ?_
    · apply ConcreteCategory.hom_ext
      intro t
      change (V.X.secEquiv U).symm (V.π.spSec U t) = axisAlgebraMap hX (C t)
      rw [Scheme.Hom.spSec_eq, RingEquiv.symm_apply_apply, axisAlgebraMap_C]
    · apply ConcreteCategory.hom_ext
      intro t
      change (D.X.secEquiv W).symm (D.π.spSec W t) = β t
      rw [Scheme.Hom.spSec_eq, RingEquiv.symm_apply_apply]
      rfl
    · apply ConcreteCategory.hom_ext
      intro s
      obtain ⟨t, rfl⟩ := (V.X.secEquiv U).surjective s
      change (D.X.secEquiv W).symm (b.hom.map𝒪.app U (V.X.secEquiv U t)) =
        τ ((V.X.secEquiv U).symm (V.X.secEquiv U t))
      rw [← b.hom.secEquiv_app, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
  · intro x t
    exact chart_constant (V := D) (σ := RingHom.id ℂ) x.val (mem x) t
  · intro a ha
    refine vanishing_of_simple (aff.preimage b.hom) _ I (cut_stalk hX hP b e hi) a ?_
    exact fun x _ hx => ha ⟨x, (hi.mem x).mp hx⟩

variable [Smooth V.π] [IsProjective V.π] [IrreducibleSpace V.X]
    (hd : ∀ z, V.π.rdim z = 1) (hn : 0 < n)
    (T : RowSelection.Tests (J.baseChange b) (σ ∘ c) (σ ∘ d))
    (Vt : RowSelection.Vertical (J.baseChange b) (σ ∘ c) (σ ∘ d))
    {H : K[X][X]} (hm : H.Monic)
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)

include hd hn T hm hk in
/-- Finiteness of the collision locus makes the ordinate primitive. Thus the given
monic generator of the curve kernel is the full characteristic polynomial. -/
private theorem chart_charpoly :
    let := (axisAlgebraMap hX).toAlgebra
    ∀ [Module.Finite K[X] (J.axisRing c)] [Module.Free K[X] (J.axisRing c)],
      H = (Algebra.lmul K[X] (J.axisRing c) (axisOrdinate hP)).charpoly := by
  intro alg fin free
  have : CharZero K := ⟨fun m n e => CharZero.cast_injective (R := ℂ)
    (by simpa only [map_natCast] using congrArg σ e)⟩
  have := b.smooth_π
  have : IsFinite (planeMap hP).hom := planeMap_finite hP hn
  obtain ⟨U, hU, iso⟩ := Projection.generic_degree_one σ hd (planeMap hP)
    (descend_collisions (J.baseChange_planeMap c d b hP)
      (finite_collisions _ T (Projection.collision_finite D
        (fun z => (b.rdim_π z).trans (hd _)))))
  have := V.π.isIntegral_of_smooth
  obtain ⟨aff, hne, _, hi, _, _⟩ := axisChart_finite_free hX hd hn
  have eq := axis_kernel hX hP aff hi (fun hx => axisOrdinate_primitive hX hP hx U hU)
  exact eq_of_monic_of_associated hm (LinearMap.charpoly_monic _) (associated_of_dvd_dvd
    ((hk _).mp ((eq _).mpr dvd_rfl)) ((eq _).mp ((hk _).mpr dvd_rfl)))

include hd hn T Vt hm hk in
/-- The extra horizontal branch contributes the factor indexed by `none`. -/
private theorem chart_product (e : Label (J.baseChange_plane_generates c d b hP))
    [Fintype (CurveFibre (J.baseChange_plane_generates c d b hP) e)] :
    let g := J.baseChange_plane_generates c d b hP
    (X * H).map (eval₂RingHom σ (coords g e 0)) =
      ∏ i : Option (CurveFibre g e), (X - C (read g e i)) := by
  intro g
  let := (axisAlgebraMap hX).toAlgebra
  obtain ⟨aff, _, _, _, fin, free⟩ := axisChart_finite_free hX hd hn
  have card := rank_at_node hX hP b T Vt aff e
  have prod := (charpoly_of_evaluations (A := J.axisRing c)
    (eval₂RingHom σ (coords g e 0)) (character hP b e) (character_axis hX hP b e)
    (character_injective hP b e aff) card (axisOrdinate hP)).2
  rw [Polynomial.map_mul, map_X, chart_charpoly hX hP b hd hn T hm hk, prod,
    Fintype.prod_option]
  simp only [character_ordinate, read, map_zero, sub_zero]

include hd hn T Vt hm hk in
/-- Each labelled point has exactly two branches with the specified ordinate
among all points of its vertical fibre, including the joining line. -/
theorem joined_vertical_double (e : Label (J.baseChange_plane_generates c d b hP)) :
    let g := J.baseChange_plane_generates c d b hP
    Node.VerticalDouble (centered σ (coords g e 0) (coords g e 1) (X * H)) := by
  classical
  intro g
  have : IsProjective D.π :=
    MorphismProperty.of_isPullback (P := @IsProjective) b.pb inferInstance
  have := finite_curveFibre g hn (JoinedPlane.axis_generates b hX) e
  let := Fintype.ofFinite (CurveFibre g e)
  let r := coords g e 0
  let s := coords g e 1
  have shift : (evalRingHom (0 : ℂ)).comp (eval₂RingHom (C.comp σ) (X + C r)) =
      eval₂RingHom σ r := by
    apply Polynomial.ringHom_ext
    · intro t
      simp
    · simp
  have eq : (centered σ r s (X * H)).map (evalRingHom 0) =
      ((X * H).map (eval₂RingHom σ r)).comp (X + C s) := by
    rw [centered, map_comp, map_map, shift]
    simp
  change Node.VerticalDouble (centered σ r s (X * H))
  unfold Node.VerticalDouble
  rw [eq]
  exact vertical_pair (read g e) _ s (branchIndex g T Vt e)
    (branchIndex_injective g T Vt e) (read_iff g T Vt e)
    (chart_product hX hP b hd hn T Vt hm hk e)

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes
