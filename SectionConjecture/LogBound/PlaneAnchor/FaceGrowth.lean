import SectionConjecture.LogBound.PlaneAnchor.Inverse
import SectionConjecture.LogBound.PlaneAnchor.ContourTest
import SectionConjecture.LogBound.PlaneAnchor.Untwist
import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
# Growth of the limiting quotient panel

Apply the smooth bound along a marked contour on the punctured chart.
The contour, logarithmic parameter, nilpotent twist, holomorphic limit
and quotient comparison are in the same frames. Both the period and its
inverse descend to the central quotient without an equivariant splitting.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Face

open Matrix Metric
open scoped Kronecker
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    {P : PlaneChart S z F} {c : Contour} {n m : Type}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Moderate growth at the section from the smooth periods and their untwisted
extension on the transverse disc. Here `U s λ` is expressed in the normalized
parameter of the disc, so the original time is `radius F s * λ`. -/
theorem moderate_center (D : Disc F) (V : Lift P c)
    {R : P.star.U.H.Mark → GL n ℂ} (hR : Moderate R)
    (N : Matrix n n ℂ) (hN : IsNilpotent N) (U : S.H.Mark → ℂ → GL n ℂ)
    (h : ∀ s i j, DiffContOnCl ℂ (fun w => (U s w).val i j) (ball (0:ℂ) 1))
    (twist : ∀ s t, R (V.v (s,t)) =
      nilExp (c.arg (radius F s) t • N) * U s (c.z t)) :
    Moderate (fun s => U s 0) := by
  intro X _ _ _ x hx ha g hg
  let y := fun t : X × ℝ => V.v (x t.1, t.2)
  have hy : Continuous y :=
    V.v.continuous.comp ((hx.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨hsa, hmarks⟩ := V.test D ha hg
  have hb := hR y hy hsa (liftBound g) hmarks
  have hu : (liftBound g).Pair (fun t : X × ℝ => U (x t.1) (c.z t.2)) :=
    pair_untwist hN (c.bound_arg (D.growth g x hg).2.2)
      (hb.congr fun t => twist (x t.1) t.2)
  exact ⟨center g c.z c.covers (fun t w => (U (x t) w).val) (fun t => h (x t)) hu.1,
    center g c.z c.covers (fun t w => ((U (x t) w)⁻¹).val)
      (fun t => diffContOnCl_inv _ (h (x t))) hu.2⟩

/-- The limiting comparison of Hom takes the matrix of the plane factor
and the inverse transpose of the Legendre factor in that order. -/
theorem moderate_hom_quotient {l : Type} [Fintype l] [DecidableEq l]
    {U : S.H.Mark → GL n ℂ} {B : S.H.Mark → GL l ℂ} (hU : Moderate U) (hB : Moderate B)
    (Y : S.H.Mark → GL m ℂ) (q : Matrix m (n × l) ℂ)
    (d : Matrix m (n × l) S.A) (e : Matrix (n × l) m S.A) (de : d * e = 1)
    (eq : ∀ s, q * ((U s).val ⊗ₖ (B s).invᵀ) = (Y s).val * d.map (S.H.eval s)) :
    Moderate Y := by
  refine moderate_quotient (U := fun s => glTens (U s, glDual (B s))) ?_ Y q d e de eq
  intro X _ _ _ x hx ha g hg
  obtain ⟨u, u'⟩ := hU x hx ha g hg
  obtain ⟨b, b'⟩ := hB x hx ha g hg
  exact ⟨fun i j => (u i.1 j.1).mul (b' j.2 i.2),
    fun i j => (u' i.1 j.1).mul (b j.2 i.2)⟩

end SectionConjecture.LogBound.PlaneAnchor.Face
