import SectionConjecture.LogBound.PlaneAnchor.MarkedSegment
import SectionConjecture.LogBound.PlaneAnchor.PlaneSegment
import SectionConjecture.LogBound.PlaneAnchor.SectionEdge

/-!
# Straight marked rays on the section of the plane pencil

The endpoint can be any mark above the prescribed coordinates.
The positive part remembers its actual logarithm and the entire
specialization of the polynomial parameters.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.ZeroSection

open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection Jacobi
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems MvPolynomial Filter
open scoped unitInterval Real Topology

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι τ : Type} [Finite τ]
    {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    [Finite ι] {P : PlaneChart S z F} (D : P.ZeroSection)

local notation "e₀" => P.sectionEdge D.ρ D.h0 D.s
local notation "axis₀" => OAI.AlgebraicGeometry.ZilberPink.Transport.splice (0 : τ → ℂ)

private lemma start (x : S.H.Pt) :
    (x.toRingHom.comp (e₀).base).comp P.p.toRingHom = eval₂Hom x.toRingHom (axis₀ 0) := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
  · rw [eval₂Hom_C]
    change x.toRingHom (D.s.ψ (D.ρ (P.p (C r)))) = _
    rw [D.hρ, aeval_C, D.zero]
    exact congrArg x.toRingHom (aeval_C _ _)
  · rw [eval₂Hom_X']
    change x.toRingHom (D.s.ψ (D.ρ (P.p (X j)))) = _
    rw [D.hρ, aeval_X, D.zero]
    cases j with
    | none => exact (congrArg x.toRingHom (map_zero _)).trans (map_zero _)
    | some i => exact (congrArg x.toRingHom (aeval_X _ i)).trans (map_zero _)

/-- Use the same locations and logarithm for the marked limit and for
the radial sweep, with the endpoint chosen by the period comparison. -/
theorem straight (x : S.H.Pt) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ (u : ℂ) (v : P.star.U.H.Mark), Puiseux.q u = w →
    P.coords (P.star.U.H.loc v) = eval₂Hom x.toRingHom (axis₀ w) →
    ∃ d : MarkedRay P.star.U.H (e₀) x.toRingHom, d.lift 1 = v ∧ d.ray.z 1 = u ∧
      (∀ t : I, (d.ray.point t).comp P.p.toRingHom =
        eval₂Hom x.toRingHom (axis₀ ((t : ℂ) * w))) ∧
      ∀ t : ↥(Set.Ioi (0 : I)),
        d.ray.z t.val = u + Real.log (t.val : ℝ) / (2 * π * Complex.I) := by
  let := P.p.toRingHom.toAlgebra
  have := P.away
  have hF : eval₂Hom x.toRingHom (axis₀ 0) F ≠ 0 := by
    rw [← D.start x]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := P.Y.A) F).map
      (x.toRingHom.comp (e₀).base)).ne_zero
  filter_upwards [P.plane_segment x 0 hF] with w h
  obtain ⟨p, y, hp, hy⟩ := h
  intro u v hu hv
  have h0 : p 0 = x.toRingHom.comp (e₀).base := by
    apply IsLocalization.ringHom_ext (Submonoid.powers F)
    change (p 0).comp P.p.toRingHom = (x.toRingHom.comp (e₀).base).comp P.p.toRingHom
    rw [hp, D.start]
    simp
  have ht (t : I) : p t (e₀).t = (t : ℝ) * Puiseux.q u := by
    rw [hu]
    exact (RingHom.congr_fun (hp t) (X none)).trans (eval₂Hom_X' _ _ _)
  have hend : P.star.U.H.loc v = y ⟨1, (zero_lt_one : (0 : I) < 1)⟩ := by
    apply P.coords_inj
    rw [hv]
    have he := hp 1
    rw [show ((1 : I) : ℂ) * w = w by simp] at he
    rw [show p 1 = _ from hy ⟨1, (zero_lt_one : (0 : I) < 1)⟩] at he
    exact he.symm
  obtain ⟨d, hv', hu', hd, hz⟩ :=
    Transport.marked_segment (e₀) x.toRingHom p h0 u ht y hy v hend
  exact ⟨d, hv', hu', fun t => (congrArg (·.comp P.p.toRingHom) (hd t)).trans (hp t),
    fun t => (hz t).2⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.ZeroSection
