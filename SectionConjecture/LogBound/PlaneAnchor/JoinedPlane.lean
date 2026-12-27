import SectionConjecture.LogBound.PlaneAnchor.ChartSpecialize
import SectionConjecture.LogBound.PlaneAnchor.FibrePoles
import SectionConjecture.LogBound.PlaneAnchor.UnionPull

/-! # The equation of the central plane fibre including the joining line

The two charts use the same labelled components and the same rows as
`PointedModel.exists_pointed_equations`. Only the chart of the projection
changes at the poles. The leading equation is separable over the ground
field, since the vertical test separates the poles on one complex fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry Polynomial

variable {K : Type} [Field K]

/-- Degree and transversality inputs for the plane primitive calculation. -/
structure PlaneLeading (N : ℕ) (F : MvPolynomial (Fin 2) K) : Prop where
  degree : F.totalDegree = N
  tail : ∃ B : MvPolynomial (Fin 2) K, B.degreeOf 1 < N ∧ B.totalDegree ≤ N ∧
    F = MvPolynomial.X 1 ^ N + B
  monic : (Adjoint.atInfinity (MvPolynomial.homogeneousComponent N F)).Monic
  full : (Adjoint.atInfinity (MvPolynomial.homogeneousComponent N F)).natDegree = N
  simple : (Adjoint.atInfinity (MvPolynomial.homogeneousComponent N F)).Separable

/-- The derivative unit required in the plane primitive calculation. -/
theorem PlaneLeading.unit {N : ℕ} {F : MvPolynomial (Fin 2) K} (h : PlaneLeading N F) :
    let f := Adjoint.atInfinity (MvPolynomial.homogeneousComponent N F)
    IsUnit (AdjoinRoot.mk f (derivative f)) :=
  derivative_unit h.simple

/-- A test on the vertical fibre supplies all the leading conditions at once. -/
theorem ChartDegrees.planeLeading {m : ℕ} {H G : K[X][X]} (h : ChartDegrees m H G)
    (hs : (X * G.map (evalRingHom 0)).Separable) :
    PlaneLeading (m + 1) (Bivariate.equivMvPolynomial K (X * H)) := by
  have e := h.attach.infinity
  have hr := h.attach.2.1
  refine ⟨h.attach.total (Nat.succ_pos m), h.attach.monic_tail (Nat.succ_pos m), ?_, ?_, ?_⟩
  · rw [e]
    exact hr.map _
  · rw [e, hr.natDegree_map, h.attach.2.2.2.1]
  · rwa [e, Polynomial.map_mul, map_X]

/-- Carry the leading conditions to any subsequent embedding, including
embeddings other than the one used to select the rows. -/
theorem ChartDegrees.planeLeading_map {m : ℕ} {H G : K[X][X]} (h : ChartDegrees m H G)
    (hs : (X * G.map (evalRingHom 0)).Separable) {L : Type} [Field L] (σ : K →+* L) :
    PlaneLeading (m + 1) (MvPolynomial.map σ (Bivariate.equivMvPolynomial K (X * H))) := by
  rw [map_bivariate, Polynomial.map_mul, map_X]
  apply (h.specialize σ).planeLeading
  rwa [map_infinity, ← map_X σ, ← Polynomial.map_mul, separable_map]

namespace JoiningSection

variable {V : SchFT K} {P Q : V.ratPt} {n : ℕ}
    {J : JoiningSection V P Q n} [Fintype J.ι] {c d : (Fin n → J.ι) → K}
    (hX : (J.L ^ n).Generates (J.axisPair c d))
    (hP : (J.L ^ n).Generates (J.planeTriple c d))

/-- The two affine ideals on the labelled components, and the conditions
at infinity for the equation used to start the smoothing. -/
structure JoinedPlane (m : ℕ) (H G : K[X][X]) : Prop where
  pos : 0 < m
  forward : ChartDegrees m H G
  reverse : ChartDegrees m G H
  first : RingHom.ker (unionPull hX hP) =
    Ideal.span {Bivariate.equivMvPolynomial K (X * H)}
  second : RingHom.ker (unionPull (reverse_axis hX) (plane_of_axis (reverse_axis hX))) =
    Ideal.span {Bivariate.equivMvPolynomial K (X * G)}
  simple : (X * G.map (evalRingHom 0)).Separable

variable {D : SchFT ℂ} {σ : K →+* ℂ} (a : SFT.Cart (Sp.map σ) D V)

local instance joinedFintype : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

/-- From the two conclusions about the plane rows of
`PointedModel.exists_pointed_equations`, with no additional genericity test. -/
theorem joined_plane [Smooth V.π] [IsProjective V.π] [IrreducibleSpace V.X]
    (hd : ∀ z, V.π.rdim z = 1) (hn : 0 < n)
    (hv : RowSelection.Vertical (J.baseChange a) (σ ∘ c) (σ ∘ d))
    (he : HasChartEquations hX hP) :
    ∃ (m : ℕ) (H G : K[X][X]), JoinedPlane hX hP m H G := by
  let := (axisAlgebraMap hX).toAlgebra
  let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
  obtain ⟨m, H, G, hm, hf, hr, h, g⟩ := he
  exact ⟨m, H, G, hm, hf, hr, unionPull_kernel hX hP h,
    unionPull_kernel (reverse_axis hX) (plane_of_axis (reverse_axis hX)) g,
    (axis_separable hX a hd hn hv hr.1 g).1⟩

end JoiningSection
end SectionConjecture.LogBound.PlaneAnchor
