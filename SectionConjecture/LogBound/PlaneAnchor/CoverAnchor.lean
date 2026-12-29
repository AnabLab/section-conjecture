import SectionConjecture.LogBound.PlaneAnchor.Rechart
import SectionConjecture.LogBound.PlaneAnchor.Reproject
import SectionConjecture.LogBound.PlaneAnchor.VerticalFibre

/-!
# Plane induction over the common level cover

The monodromy calculation can be made on a single vertical fibre before
the cover is chosen. The chart on the cover uses the same coefficients
and time, with the constant sections used for reach chosen afresh.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi FlagGeneration.CurveDetection Coefficients MvPolynomial
open OAI.AlgebraicGeometry.ZilberPink.Transport

variable [Tangent.Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ m n : Type} [Finite ι] [Finite τ]
    [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    (P : PlaneChart S z F) (hz : Charted E z)
    (hF : IsUnit (aeval (R := S.A) (splice (X (σ := τ) (R := S.A)) 0) F))
    {V : Panel 2 S.H m} {L : Coeff P.star.U.H n}
    (h : AtProjection V (PlaneChart.induction S z F hz P) L)
    (span : ∃ s, FibreSpan P.base L.toArithmeticSystem s)
    {H : Hall} (f : Pass H S.H) (hf : f.ψ.Finite) (he : f.ψ.Etale)

include hF h span hf he in
/-- A projection witness after base change, using the pulled coefficients. -/
theorem cover_projection :
    ∃ (b : CurveInduction H) (g : Pass b.star.U.H P.star.U.H),
      AtProjection (V.pull f) b (L.pull g) := by
  obtain ⟨P'⟩ := exists_rechart S z F hF f he hz
  obtain ⟨s, hs⟩ := span
  obtain ⟨g, hg, t, _, ht⟩ := exists_plane_pass P (B := asAffine H) f P' hf he
    L.toArithmeticSystem s hs
  let b := PlaneChart.induction (asAffine H) _ _ (charted_pass f he hz) P'
  refine ⟨b, g, reproject (b := PlaneChart.induction S z F hz P) (b' := b)
    f (planeMap P (B := asAffine H) f.toHom P') g (planeMap_X P (B := asAffine H) f.toHom P' none) ?_
    (planeMap_x P (B := asAffine H) f.toHom P') h ?_⟩
  · rw [hg]
    exact planeStarMap_loc P (B := asAffine H) f.toHom P'
  · exact ht.rich

include hF h span hf he in
/-- Apply induction on the new base, after the level cover is fixed. -/
theorem cover_anchor [InductionAvailable] (hi : Complex.I ∈ E)
    (fl : ∃ p : ℤ, ∀ s, (V.fiber s).F p = ⊤) : Anchor (V.pull f) := by
  obtain ⟨b, g, hb⟩ := cover_projection P hz hF h span f hf he
  obtain ⟨p, hp⟩ := fl
  exact InductionAvailable.anchor _ _ _ (f.le hi) ⟨p, fun s => hp (f.lift s)⟩ b n (L.pull g) hb

end SectionConjecture.LogBound.PlaneAnchor
