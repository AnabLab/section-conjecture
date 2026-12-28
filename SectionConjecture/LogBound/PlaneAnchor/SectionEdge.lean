import SectionConjecture.LogBound.PlaneAnchor.FaceBaseChange
import SectionConjecture.LogBound.CurveAnchor.Multiplier
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Diagram

/-!
# The strict zero section with the original punctured family

Take the section by setting the free coefficients to zero on the
face. The ambient chart and its punctured part stay unchanged. Map
this edge into the multiplier edge by setting the multiplier to one,
choosing the lift of the projection through the original marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open CurveAnchor MvPolynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι τ : Type} [Finite τ]
    {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}

/-- Split the actual pointed projection, including its lift on markings. -/
theorem face_zero (π : Pass (polyChart S τ).H S.H)
    (hπ : π.ψ = C (σ := τ) (R := S.A)) (hp : π.Pointed) :
    ∃ s : Pass S.H (polyChart S τ).H, π.comp s = Pass.id S.H ∧
      s.ψ = (aeval (R := S.A) (fun _ : τ => (0 : S.A))).toRingHom := by
  let f : (polyChart S τ).A →ₐ[E] S.A :=
    (aeval (R := S.A) (fun _ : τ => (0 : S.A))).restrictScalars E
  have h : (AffineChart.hom f).Anchored := by
    refine DFunLike.ext _ _ fun u => ?_
    rfl
  obtain ⟨s, hs, hs₀⟩ := h.exists_pointed
  refine ⟨s, Pass.eq (Hom.ext (RingHom.ext fun x => ?_)) S.H.zero
    (hp.comp hs₀), congrArg Hom.ψ hs⟩
  change s.ψ (π.ψ x) = x
  rw [hπ, hs]
  exact aeval_C _ _

variable [Finite ι] (P : PlaneChart S z F)
    (ρ : P.Y.A →+* (polyChart S τ).A) (h0 : ρ (P.p (X none)) = 0)
    (s : Pass S.H (polyChart S τ).H)

/-- On the section the ambient equation is still the same plane pencil. -/
abbrev PlaneChart.sectionEdge : Edge S.A P.star.U.A where
  A := P.Y.A
  t := P.p (X none)
  base := s.ψ.comp ρ
  loc := P.star.loc.ψ
  smooth := P.chart.smooth_t
  zero := (congrArg s.ψ h0).trans (map_zero _)
  away := P.star.inlet.away
  conn := inferInstanceAs (ConnectedSpace (PrimeSpectrum P.star.U.H.A))

/-- The projection followed along this section recovers the identity
on the full marked punctured open. -/
theorem PlaneChart.strict_section
    (M : Multiplier (Y := P.Y) (P.p (X none)) (polyChart S τ).H ρ) :
    ∃ (k : Pass P.star.U.H M.star.U.H) (l : Pass M.star.U.H P.star.U.H)
      (h : Strict (P.sectionEdge ρ h0 s) (M.edge P.chart.smooth_t h0) s.toHom k),
      l.ψ.comp P.star.loc.ψ = M.star.loc.ψ.comp M.i.ψ ∧
      l.comp k = Pass.id P.star.U.H ∧
      h.q.ambient.comp M.i.ψ = RingHom.id P.Y.A ∧ h.q.ambient M.δ = 1 := by
  let e := P.sectionEdge ρ h0 s
  obtain ⟨k, q, hq, hf, ho, ha, hu⟩ :=
    M.strict P.chart.smooth_t h0 (e := e) P.star (Pass.id P.star.U.H) s.toHom
      (RingHom.id P.Y.A) rfl rfl 1 isUnit_one (map_one _) (mul_one _).symm
  obtain ⟨l, hl, hk⟩ := M.through P.chart.smooth_t h0 (H := S.H) (e := e)
    P.star (Pass.id P.star.U.H) (RingHom.id P.Y.A) rfl k q ho ha
  exact ⟨k, l, ⟨q, hq, hf, ho⟩, hl, hk, ha, hu⟩

/-- Data shared by the section descent and the link on the full face.
The two splitting equations are equalities of marked passes. -/
structure PlaneChart.ZeroSection where
  ρ : P.Y.A →+* (polyChart S τ).A
  hρ : ∀ f, ρ (P.p f) =
    aeval (R := S.A) (OAI.AlgebraicGeometry.ZilberPink.Transport.splice
      (X : τ → MvPolynomial τ S.A) 0) f
  h0 : ρ (P.p (X none)) = 0
  π : Pass (polyChart S τ).H S.H
  hπ : π.ψ = C (σ := τ) (R := S.A)
  s : Pass S.H (polyChart S τ).H
  section_eq : π.comp s = Pass.id S.H
  zero : s.ψ = (aeval (R := S.A) (fun _ : τ => (0 : S.A))).toRingHom
  M : Multiplier (Y := P.Y) (P.p (X none)) (polyChart S τ).H ρ
  k : Pass P.star.U.H M.star.U.H
  l : Pass M.star.U.H P.star.U.H
  square : Strict (P.sectionEdge ρ h0 s) (M.edge P.chart.smooth_t h0) s.toHom k
  hl : l.ψ.comp P.star.loc.ψ = M.star.loc.ψ.comp M.i.ψ
  marked : l.comp k = Pass.id P.star.U.H
  ambient : square.q.ambient.comp M.i.ψ = RingHom.id P.Y.A
  unit : square.q.ambient M.δ = 1

/-- Construct both marked splittings before choosing any plane coefficient. -/
theorem PlaneChart.zero_section (hF : IsUnit (aeval (R := S.A)
    (OAI.AlgebraicGeometry.ZilberPink.Transport.splice (X : τ → MvPolynomial τ S.A) 0) F)) :
    Nonempty P.ZeroSection := by
  obtain ⟨ρ, π, hρ, h0, hπ, hp⟩ := Transport.face_projection P hF
  obtain ⟨s, hs, hs'⟩ := face_zero π hπ hp
  have ht : P.p (X none) ≠ 0 := by
    intro he
    exact P.star.inlet.unit.ne_zero ((congrArg P.star.loc.ψ he).trans (map_zero _))
  obtain ⟨M⟩ := Multiplier.exists_of_ne (Y := P.Y) (D := (polyChart S τ).H) ht ρ
  obtain ⟨k, l, q, hl, hm, ha, hu⟩ := P.strict_section ρ h0 s M
  exact ⟨⟨ρ, hρ, h0, π, hπ, s, hs, hs', M, k, l, q, hl, hm, ha, hu⟩⟩

end SectionConjecture.LogBound.PlaneAnchor
