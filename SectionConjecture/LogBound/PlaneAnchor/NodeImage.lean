import SectionConjecture.LogBound.PlaneAnchor.NodeCover

/-! # The full image of the labelled normalization on complex points

Use the two kernel equations for one projection. In particular, the second
equation accounts for the entire fibre missing from the first chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

open AlgebraicGeometry Polynomial

variable {K : Type} [Field K]

/-- Points of the joined plane curve in the two prescribed charts, with
the original ordering of the three homogeneous coordinates. -/
def onPlane (σ : K →+* ℂ) (H G : K[X][X]) (z : Plane) : Prop :=
  (∃ r s : ℂ, PSpace.Rep (PSpace.relPt z) ![s, 1, r] ∧
    (X * H).eval₂ (eval₂RingHom σ r) s = 0) ∨
  (∃ r s : ℂ, PSpace.Rep (PSpace.relPt z) ![s, r, 1] ∧
    (X * G).eval₂ (eval₂RingHom σ r) s = 0)

private theorem on_line (σ : K →+* ℂ) (H G : K[X][X]) (z : Line) :
    onPlane σ H G (line z) := by
  obtain ⟨v, hv⟩ := PSpace.exists_rep (PSpace.relPt (line z))
  have h0 : v 0 = 0 := ((PSpace.relEmb_pt_range (Fin.succEmb 2) hv).mp
    ⟨z, rfl⟩) 0 (by simp [Fin.coe_succEmb, Fin.range_succ])
  obtain ⟨i, hi⟩ := hv.unimod.exists_isUnit
  fin_cases i
  · simp [h0] at hi
  · change IsUnit (v 1) at hi
    left
    refine ⟨(v 1)⁻¹ * v 2, 0, ?_, by simp⟩
    have eq : hi.unit⁻¹ • v = ![0, 1, (v 1)⁻¹ * v 2] := by
      funext j
      change (↑(hi.unit⁻¹) : ℂ) * v j = _
      rw [Units.val_inv_eq_inv_val, hi.unit_spec]
      fin_cases j <;> simp [h0, hi.ne_zero]
    exact eq ▸ hv.unit_smul _
  · change IsUnit (v 2) at hi
    right
    refine ⟨(v 2)⁻¹ * v 1, 0, ?_, by simp⟩
    have eq : hi.unit⁻¹ • v = ![0, (v 2)⁻¹ * v 1, 1] := by
      funext j
      change (↑(hi.unit⁻¹) : ℂ) * v j = _
      rw [Units.val_inv_eq_inv_val, hi.unit_spec]
      fin_cases j <;> simp [h0, hi.ne_zero]
    exact eq ▸ hv.unit_smul _

variable {V : SchFT K} {P Q : V.ratPt} {n : ℕ}
  {J : JoiningSection V P Q n} [Fintype J.ι]
  {c d : (Fin n → J.ι) → K}
  (hX : (J.L ^ n).Generates (J.axisPair c d))
  (hP : (J.L ^ n).Generates (J.planeTriple c d))
  {D : SchFT ℂ} {σ : K →+* ℂ} (a : SFT.Cart (Sp.map σ) D V)

local instance nodeImageFintype : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

private theorem on_curve {H : K[X][X]}
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (x : D.ratPt) (hx : x.val.support ∈ (J.baseChange a).movingChart (σ ∘ c)) :
    (X * H).eval₂ (eval₂RingHom σ
      (x.val.eval ((J.baseChange a).movingRatio (σ ∘ c) (σ ∘ d))))
      (x.val.eval ((J.baseChange a).ordinate (σ ∘ c))) = 0 := by
  let z := x.val.support
  have hz := (chart_iff a J c z).mpr hx
  let τ := (D.X.germOs _ z hz).comp (a.hom.app _).hom
  have base : τ.comp (axisAlgebraMap hX) = _ := germ_base hX a z hz
  have ord : τ (axisOrdinate hP) = _ := germ_ordinate hP a z hz
  have eq : H.eval₂ (axisAlgebraMap hX) (axisOrdinate hP) = 0 := (hk H).mpr (dvd_refl _)
  have ev := congrArg x.val.evalOs (congrArg τ eq)
  simp only [hom_eval₂, map_zero] at ev
  erw [base, ord] at ev
  have ec : x.val.evalOs.comp (eval₂RingHom ((D.π.pt (D.X.ptOs z)).toRingHom.comp σ)
      ((J.baseChange a).movingRatio (σ ∘ c) (σ ∘ d) z)) =
      eval₂RingHom σ (x.val.eval ((J.baseChange a).movingRatio (σ ∘ c) (σ ∘ d))) := by
    apply Polynomial.ringHom_ext
    · intro t
      simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      rw [← Scheme.Hom.spCoord_apply, ← Scheme.pt.eval_def, Scheme.Hom.eval_spCoord,
        x.property, Sp.toRingHom_pt, RingHom.id_apply]
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      rfl
  erw [ec] at ev
  rw [eval₂_mul]
  exact mul_eq_zero_of_right _ ev

/-- The pointwise off-node and node tests use the image of exactly this map.
No base change of the kernel or choice of new plane rows is needed. -/
theorem onPlane_iff [Smooth V.π] [IsProjective V.π] [IrreducibleSpace V.X]
    (hd : ∀ z, V.π.rdim z = 1) (hn : 0 < n) {H G : K[X][X]}
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (hk' : let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
           ∀ f, aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) f = 0 ↔ G ∣ f)
    (z : Plane) :
    onPlane σ H G z ↔ z ∈ Set.range (image (J.baseChange_plane_generates c d a hP)) := by
  constructor
  · rintro (⟨r, s, hz, he⟩ | ⟨r, s, hz, he⟩)
    · have u := axisChart_finite_free hX hd hn
      exact image_chart hX hP a u.1 hk u.2.2.2.2.1 r s he z hz
    · have u := axisChart_finite_free (reverse_axis hX) hd hn
      exact image_reverse hX hP a u.1 hk' u.2.2.2.2.1 r s he z hz
  rintro ⟨x | y, rfl⟩
  · obtain ⟨i, hi⟩ := hX.exists_isUnit (a.hom x.val.support)
    fin_cases i
    · have hx := (chart_iff a J d x.val.support).mp
        ((J.planeSection_regular d).mem_unitOpen.mpr hi)
      exact Or.inr ⟨_, _, reverse_rep (J.baseChange_plane_generates c d a hP) x hx,
        on_curve (reverse_axis hX) (plane_of_axis (reverse_axis hX)) a hk' x hx⟩
    · have hx := (chart_iff a J c x.val.support).mp
        ((J.planeSection_regular c).mem_unitOpen.mpr hi)
      exact Or.inl ⟨_, _, chart_rep (J.baseChange_plane_generates c d a hP) x hx,
        on_curve hX hP a hk x hx⟩
  · exact on_line σ H G y

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes
