import SectionConjecture.LogBound.PlaneAnchor.NodeGerm
import SectionConjecture.LogBound.PlaneAnchor.AxisOverlap
import OAI.NumberTheory.Transcendence.Geo.An.InvariantCover

/-! # Lifting the points of the plane equation to the original curve

The pointwise fibre tests on the disjoint union start on its image. Here we
supply membership in that image on the plane chart. Lift the evaluated
polynomial ring through the integral affine algebra, even over an ordinate
at which several points of the normalization coincide.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

open AlgebraicGeometry Polynomial OAI.NumberTheory.Transcendence

variable {K : Type} [Field K] {V : SchFT K} {P Q : V.ratPt} {n : ℕ}
  {J : JoiningSection V P Q n} [Fintype J.ι]
  {c d : (Fin n → J.ι) → K}
  (hX : (J.L ^ n).Generates (J.axisPair c d))
  (hP : (J.L ^ n).Generates (J.planeTriple c d))
  {D : SchFT ℂ} {σ : K →+* ℂ} (a : SFT.Cart (Sp.map σ) D V)

local instance nodeCoverFintype : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

private theorem lift_character {H : K[X][X]}
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (hf : (axisAlgebraMap hX).Finite) (r s : ℂ) (he : H.eval₂ (eval₂RingHom σ r) s = 0) :
    ∃ f : J.axisRing c →+* ℂ,
      f.comp (axisAlgebraMap hX) = eval₂RingHom σ r ∧ f (axisOrdinate hP) = s := by
  let F := eval₂RingHom (axisAlgebraMap hX) (axisOrdinate hP)
  let e := eval₂RingHom (eval₂RingHom σ r) s
  have hi : F.IsIntegral := by
    intro z
    apply RingHom.IsIntegralElem.of_comp (f := C)
    rw [show F.comp C = axisAlgebraMap hX from eval₂RingHom_comp_C ..]
    exact RingHom.IsIntegral.of_finite hf z
  have hker : RingHom.ker F ≤ RingHom.ker e := by
    intro p hp
    obtain ⟨q, rfl⟩ := (hk p).mp (RingHom.mem_ker.mp hp)
    rw [RingHom.mem_ker, map_mul, show e H = 0 from he, zero_mul]
  obtain ⟨f, eq⟩ := lift_algClosed_of_integral hi e hker
  refine ⟨f, ?_, ?_⟩
  · have t := congrArg (fun u : K[X][X] →+* ℂ => u.comp C) eq
    simpa only [F, e, RingHom.comp_assoc, eval₂RingHom_comp_C] using t
  · simpa only [F, e, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X] using
      DFunLike.congr_fun eq X

include a in
private theorem of_character (aff : IsAffineOpen (J.axisOpen c)) (r s : ℂ)
    (f : J.axisRing c →+* ℂ) (hf : f.comp (axisAlgebraMap hX) = eval₂RingHom σ r)
    (hs : f (axisOrdinate hP) = s) :
    ∃ x : D.ratPt, x.val.support ∈ (J.baseChange a).movingChart (σ ∘ c) ∧
      x.val.eval ((J.baseChange a).movingRatio (σ ∘ c) (σ ∘ d)) = r ∧
      x.val.eval ((J.baseChange a).ordinate (σ ∘ c)) = s := by
  let y := aff.genericPt.map f
  have hy : y.support ∈ J.axisOpen c := aff.generic_mem (Sp.map f (IsLocalRing.closedPoint ℂ))
  have ev (b : J.axisRing c) : y.evalOs (V.X.germOs _ y.support hy b) = f b := by
    have := ((aff.generic_reads b).map f).eval
    rw [Scheme.pt.eval_def, V.X.rawOf_apply b hy] at this
    exact this
  have ee : V.π.pt y = Sp.pt σ := by
    rw [← Sp.pt_toRingHom (V.π.pt y)]
    congr 1
    ext t
    have u := DFunLike.congr_fun hf (C t)
    rw [RingHom.comp_apply, axisAlgebraMap_C, ← ev, germ_scalar, ← Scheme.pt.eval_def,
      Scheme.Hom.eval_spCoord, coe_eval₂RingHom, eval₂_C] at u
    exact u
  let x := a.ratEquiv.symm ⟨y, ee⟩
  have ex : (a.ratEquiv x).val = y := congrArg Subtype.val (a.ratEquiv.apply_symm_apply _)
  refine ⟨x, (chart_iff a J c _).mp ?_, ?_, ?_⟩
  · rw [← ex, a.ratEquiv_val, Scheme.pt.support_pt] at hy
    exact hy
  · have u := DFunLike.congr_fun hf X
    rw [RingHom.comp_apply, ← ev, germ_axisAlgebraMap_X, map_mul, ← Scheme.pt.eval_def,
      ← Scheme.pt.eval_def, Scheme.pt.eval_rinv, ← ex, coe_eval₂RingHom, eval₂_X] at u
    rw [J.baseChange_planeSection_eval d a, J.baseChange_planeSection_eval c a] at u
    rw [movingRatio_eval, div_eq_mul_inv]
    exact u
  · rw [← ev, germ_axisOrdinate, map_mul, ← Scheme.pt.eval_def, ← Scheme.pt.eval_def,
      Scheme.pt.eval_rinv, ← ex] at hs
    rw [← J.baseChange_coord_eval a, J.baseChange_planeSection_eval c a] at hs
    rw [ordinate, map_mul, Scheme.pt.eval_rinv, planeSection_eval]
    exact hs

/-- A zero of the original curve equation lifts over the prescribed base
embedding, with both affine coordinates unchanged. -/
theorem curve_cover {H : K[X][X]} (aff : IsAffineOpen (J.axisOpen c))
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (hf : (axisAlgebraMap hX).Finite) (r s : ℂ) (he : H.eval₂ (eval₂RingHom σ r) s = 0) :
    ∃ x : D.ratPt, x.val.support ∈ (J.baseChange a).movingChart (σ ∘ c) ∧
      x.val.eval ((J.baseChange a).movingRatio (σ ∘ c) (σ ∘ d)) = r ∧
      x.val.eval ((J.baseChange a).ordinate (σ ∘ c)) = s := by
  obtain ⟨f, h₁, h₂⟩ := lift_character hX hP hk hf r s he
  exact of_character hX hP a aff r s f h₁ h₂

/-- Membership in the image required by the off-node test on the first chart.
At zero ordinate take the point on the line, including over joining nodes. -/
theorem image_chart {H : K[X][X]} (aff : IsAffineOpen (J.axisOpen c))
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (hf : (axisAlgebraMap hX).Finite) (r s : ℂ)
    (he : (X * H).eval₂ (eval₂RingHom σ r) s = 0)
    (z : Plane) (hz : PSpace.Rep (PSpace.relPt z) ![s, 1, r]) :
    z ∈ Set.range (image (J.baseChange_plane_generates c d a hP)) := by
  rw [eval₂_mul, eval₂_X] at he
  rcases mul_eq_zero.mp he with hs | h
  · have hl : z ∈ Set.range line := by
      rw [line, PSpace.relEmb_pt_range (Fin.succEmb 2) hz]
      simp [Fin.coe_succEmb, Fin.range_succ, hs]
    obtain ⟨y, hy⟩ := hl
    exact ⟨.inr y, hy⟩
  · obtain ⟨x, hx, hr, hs⟩ := curve_cover hX hP a aff hk hf r s h
    have hrp := chart_rep (J.baseChange_plane_generates c d a hP) x hx
    erw [hr, hs] at hrp
    exact ⟨.inl x, PSpace.relPt_injective (hrp.unique hz)⟩

theorem reverse_rep {W : SchFT ℂ} {A B : W.ratPt}
    {L : JoiningSection W A B n} [Fintype L.ι] {u v : (Fin n → L.ι) → ℂ}
    (g : (L.L ^ n).Generates (L.planeTriple u v)) (x : W.ratPt)
    (hx : x.val.support ∈ L.movingChart v) :
    PSpace.Rep (PSpace.relPt ((planeMap g).pt x))
      ![x.val.eval (L.ordinate v), x.val.eval (L.movingRatio v u), 1] := by
  let b : ℂˣ := ((Scheme.isUnit_of_mem_unitOpen hx).map x.val.evalOs).unit
  have hb : (b : ℂ) = x.val.eval (L.planeSection v) := rfl
  have hn : x.val.eval (L.planeSection v) ≠ 0 := hb ▸ b.ne_zero
  have eq : b⁻¹ • ![x.val.eval L.coord, x.val.eval (L.planeSection u),
        x.val.eval (L.planeSection v)] =
      ![x.val.eval (L.ordinate v), x.val.eval (L.movingRatio v u), 1] := by
    funext i
    change (↑(b⁻¹) : ℂ) * _ = _
    rw [Units.val_inv_eq_inv_val, hb]
    fin_cases i <;> simp [hn, movingRatio, ordinate, Scheme.pt.eval_rinv, mul_comm]
  rw [← eq]
  exact (planeMap_rep g x).unit_smul _

/-- The same image contains every zero in the chart at infinity. Only the
chart algebra uses the reversed rows. Keep the original projective map. -/
theorem image_reverse {G : K[X][X]} (aff : IsAffineOpen (J.axisOpen d))
    (hk : let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
          ∀ f, aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) f = 0 ↔ G ∣ f)
    (hf : (axisAlgebraMap (reverse_axis hX)).Finite) (r s : ℂ)
    (he : (X * G).eval₂ (eval₂RingHom σ r) s = 0)
    (z : Plane) (hz : PSpace.Rep (PSpace.relPt z) ![s, r, 1]) :
    z ∈ Set.range (image (J.baseChange_plane_generates c d a hP)) := by
  rw [eval₂_mul, eval₂_X] at he
  rcases mul_eq_zero.mp he with hs | h
  · have hl : z ∈ Set.range line := by
      rw [line, PSpace.relEmb_pt_range (Fin.succEmb 2) hz]
      simp [Fin.coe_succEmb, Fin.range_succ, hs]
    obtain ⟨y, hy⟩ := hl
    exact ⟨.inr y, hy⟩
  · obtain ⟨x, hx, hr, hs⟩ := curve_cover (reverse_axis hX) (plane_of_axis (reverse_axis hX))
      a aff hk hf r s h
    have hrp := reverse_rep (J.baseChange_plane_generates c d a hP) x hx
    erw [hr, hs] at hrp
    exact ⟨.inl x, PSpace.relPt_injective (hrp.unique hz)⟩

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes
