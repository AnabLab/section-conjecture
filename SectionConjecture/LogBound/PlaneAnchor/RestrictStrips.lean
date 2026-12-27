import SectionConjecture.LogBound.PlaneAnchor.StripLocation

/-!
# Restricting marked strips to the original plane chart

Pull the strips on the full face with a transverse time coordinate back to the original
plane chart, retaining the location comparison for every mark and logarithm. This is
C2.15 of the plane anchor construction on issue #2721 (issue #3561).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Filter MvPolynomial
open scoped Topology

/-- Pull the located strips on the full face with a transverse time coordinate
back to the original open chart. The location comparison uses every sheet
near each point of the face. -/
theorem strips_of_product {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} (P : PlaneChart S z F)
    (π : Pass (polyChart S τ).H S.H)
    (hπ : π.ψ = MvPolynomial.C (σ := τ) (R := S.A))
    {n : Type} [Fintype n] [DecidableEq n] (V : Panel 2 P.star.U.H n)
    (patches : ∀ d : (polyChart S τ).H.Pt,
      ∃ T : MarkedStrip V (d, (0 : ℂ)) Prod.snd,
        P.Located T.mark (fun y => π.pt y.1)
          (fun y j => y.1 (MvPolynomial.X (R := S.A) (σ := τ) j)) (d, 0) Prod.snd) :
    ∀ x : P.Y.Pt, x (P.p (MvPolynomial.X none)) = 0 →
      ∃ T : MarkedStrip V x (fun y => y (P.p (MvPolynomial.X none))), ∀ᶠ y in 𝓝 x, ∀ s u,
        P.star.loc.pt (P.star.U.H.loc s) = y → Puiseux.q u = y (P.p (MvPolynomial.X none)) →
        P.star.U.H.loc s = P.star.U.H.loc (T.mark y u) := by
  let r : MvPolynomial τ S.A →ₐ[E] MvPolynomial (Option τ) S.A :=
    { (rename (some : τ → Option τ)).toRingHom with
      commutes' := fun c ↦ by
        change rename some (C (algebraMap E S.A c)) = C (algebraMap E S.A c)
        exact rename_C _ _ }
  let f : Hom P.Y.H (polyChart S τ).H :=
    AffineChart.hom (P.p.comp r)
  have hf (y : P.Y.Pt) (a : MvPolynomial τ S.A) :
      f.pt y a = y (P.p (rename some a)) := rfl
  let v (y : P.Y.Pt) : (polyChart S τ).H.Pt × ℂ :=
    (f.pt y, y (P.p (X none)))
  have hv : Continuous v := f.pt.continuous.prodMk (Sol.continuous_apply _)
  intro x hx
  obtain ⟨T, hl⟩ := patches (f.pt x)
  have hcenter : v x = (f.pt x, 0) := Prod.ext rfl hx
  have ht : Tendsto v (𝓝 x) (𝓝 (f.pt x, 0)) := by
    rw [← hcenter]
    exact hv.continuousAt
  let R : MarkedStrip V x (fun y ↦ y (P.p (X none))) :=
    { mark := fun y u ↦ T.mark (v y) u
      N := T.N
      square := T.square
      U := fun y ↦ T.U (v y)
      unit := by
        rw [hcenter]
        exact T.unit
      regular := by
        filter_upwards [ht.eventually T.regular] with y hy
        exact hy.comp hv.continuousAt
      loc := ht.eventually T.loc
      period := ht.eventually T.period }
  have hcoords (y : P.Y.Pt) (a : P.star.U.H.Pt) (ha : P.star.loc.pt a = y) :
      P.coords a = eval₂Hom (π.pt (f.pt y)).toRingHom
        (Transport.splice (fun j ↦ f.pt y (X j)) (y (P.p (X none)))) := by
    have he (p : MvPolynomial (Option τ) S.A) : P.coords a p = y (P.p p) := by
      change (P.star.loc.pt a) (P.p p) = y (P.p p)
      rw [ha]
    refine MvPolynomial.ringHom_ext (fun b ↦ ?_) (fun i ↦ ?_)
    · rw [he, eval₂Hom_C]
      change y (P.p (C b)) = f.pt y (π.ψ b)
      rw [hπ]
      change y (P.p (C b)) = y (P.p (rename some (C b)))
      rw [rename_C]
    · cases i with
      | none =>
        rw [he, eval₂Hom_X']
        rfl
      | some j =>
        rw [he, eval₂Hom_X']
        change y (P.p (X (some j))) = f.pt y (X j)
        rw [hf, rename_X]
  refine ⟨R, ?_⟩
  filter_upwards [ht.eventually hl.on_sheet] with y hy
  intro s u hs hu
  exact (hy u hu _ (hcoords y _ hs)).1.symm

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
