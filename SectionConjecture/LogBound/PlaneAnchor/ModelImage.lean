import SectionConjecture.LogBound.PlaneAnchor.JoinedPlane
import SectionConjecture.LogBound.PlaneAnchor.NodeImage

/-! # One pair of equations for the joined plane and its labelled fibres

The kernel on both components determines the monic equation uniquely.
This lets us work with the equations already used at infinity while testing
the vertical fibres using the characteristic polynomial of the ordinate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.JoinedPlane

open AlgebraicGeometry CategoryTheory Polynomial

variable {K : Type} [Field K]

private theorem unique_monic {A B : K[X][X]} (ha : A.Monic) (hb : B.Monic)
    (eq : Ideal.span {Bivariate.equivMvPolynomial K (X * A)} =
      Ideal.span {Bivariate.equivMvPolynomial K (X * B)}) :
    A = B := by
  have div (P Q : K[X][X])
      (e : Ideal.span {Bivariate.equivMvPolynomial K P} =
        Ideal.span {Bivariate.equivMvPolynomial K Q}) : P ∣ Q := by
    rw [← map_dvd_iff (Bivariate.equivMvPolynomial K), ← Ideal.mem_span_singleton, e]
    exact Ideal.subset_span (Set.mem_singleton _)
  apply mul_left_cancel₀ (X_ne_zero (R := K[X]))
  exact eq_of_monic_of_associated (monic_X.mul ha) (monic_X.mul hb)
    (associated_of_dvd_dvd (div _ _ eq) (div _ _ eq.symm))

variable {V : SchFT K} {P Q : V.ratPt} {n : ℕ}
  {J : JoiningSection V P Q n} [Fintype J.ι]
  {c d : (Fin n → J.ι) → K}
  {hX : (J.L ^ n).Generates (J.axisPair c d)}
  {hP : (J.L ^ n).Generates (J.planeTriple c d)}
  {m : ℕ} {H G : K[X][X]} (L : JoinedPlane hX hP m H G)

include L

/-- Recover the two curve equations from the original chart tests,
even if the equations have been chosen independently. -/
theorem curve_kernels (he : HasChartEquations hX hP) :
    let := (axisAlgebraMap hX).toAlgebra
    let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
    (∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f) ∧
      (∀ f, aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) f = 0 ↔ G ∣ f) := by
  intro _ _
  obtain ⟨_, H', G', _, hh, hg, h, g⟩ := he
  have e₁ := unique_monic L.forward.1 hh.1 (L.first.symm.trans (unionPull_kernel hX hP h))
  have e₂ := unique_monic L.reverse.1 hg.1 (L.second.symm.trans
    (unionPull_kernel (reverse_axis hX) (plane_of_axis (reverse_axis hX)) g))
  rw [e₁, e₂]
  exact ⟨h, g⟩

variable [Smooth V.π] [IsProjective V.π] [IrreducibleSpace V.X]
  (hd : ∀ z, V.π.rdim z = 1) (hn : 0 < n)

include hd hn

/-- Compatibility with the characteristic polynomial used in the branch
calculation. The generic isomorphism is part of the pointed-axis choice. -/
theorem charpoly (U : (planeMap hP).hom.image.Opens)
    (hΩ : (U : Set (planeMap hP).hom.image).Nonempty)
    [IsIso ((planeMap hP).hom.toImage ∣_ U)] :
    let := (axisAlgebraMap hX).toAlgebra
    ∀ [Module.Finite K[X] (J.axisRing c)] [Module.Free K[X] (J.axisRing c)],
      H = (Algebra.lmul K[X] (J.axisRing c) (axisOrdinate hP)).charpoly := by
  intro _ _ _
  have := V.π.isIntegral_of_smooth
  obtain ⟨aff, hc, _, hi, _, _⟩ := axisChart_finite_free hX hd hn
  have hk := axis_kernel hX hP aff hi (fun hx => axisOrdinate_primitive hX hP hx U hΩ)
  exact unique_monic L.forward.1 (LinearMap.charpoly_monic _)
    (L.first.symm.trans (unionPull_kernel hX hP hk))

variable {D : SchFT ℂ} {σ : K →+* ℂ} (a : SFT.Cart (Sp.map σ) D V)

local instance joinedImageFintype : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

omit L hd hn [Smooth V.π] [IsProjective V.π] [IrreducibleSpace V.X] in
/-- The axis used in the branch count is the pullback of the original axis. -/
theorem axis_generates (h : (J.L ^ n).Generates (J.axisPair c d)) :
    ((J.baseChange a).L ^ n).Generates ((J.baseChange a).axisPair (σ ∘ c) (σ ∘ d)) := by
  have e : (J.baseChange a).axisPair (σ ∘ c) (σ ∘ d) =
      fun i => a.hom.rawMap (J.axisPair c d i) := by
    funext i
    fin_cases i
    · exact J.baseChange_planeSection d a
    · exact J.baseChange_planeSection c a
  rw [e]
  change (a.hom.lineMap J.L ^ n).Generates _
  rw [← map_pow]
  exact h.pull a.hom

/-- The full equation on both charts cuts out the labelled image. -/
theorem image_iff (he : HasChartEquations hX hP) (z : Nodes.Plane) :
    Nodes.onPlane σ H G z ↔
      z ∈ Set.range (Nodes.image (J.baseChange_plane_generates c d a hP)) :=
  Nodes.onPlane_iff hX hP a hd hn (L.curve_kernels he).1 (L.curve_kernels he).2 z

/-- The off-node test for every solution of the two-chart plane equation. -/
theorem off (he : HasChartEquations hX hP)
    (z : Nodes.Plane)
    (hz : Nodes.onPlane σ H G z)
    (ho : z ∉ Set.range (Nodes.node (J.baseChange_plane_generates c d a hP))) :
    ∃! y, Nodes.image (J.baseChange_plane_generates c d a hP) y = z :=
  Nodes.off _ z ((L.image_iff hd hn a he z).mp hz) ho

/-- Every label gives a solution of the same equation, with both lifts. -/
theorem node_mem (he : HasChartEquations hX hP)
    (e : Nodes.Label (J.baseChange_plane_generates c d a hP)) :
    Nodes.onPlane σ H G (Nodes.node (J.baseChange_plane_generates c d a hP) e) :=
  (L.image_iff hd hn a he _).mpr ⟨_, Nodes.image_branch _ true e⟩

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.JoinedPlane
