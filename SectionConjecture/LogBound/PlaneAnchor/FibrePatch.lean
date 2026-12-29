import SectionConjecture.LogBound.PlaneAnchor.FinitePatch
import OAI.NumberTheory.Transcendence.Geo.An.Arrow
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

/-!
# Finiteness of the affine coordinates after taking a complex fibre
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory MvPolynomial PlaneEquation PlaneTest

variable {R A : Type} [CommRing R] [IsNoetherianRing R] [CommRing A]
    {d : ℕ} (a : Terms d → R) {V C Z : SchFT A} {σ : A →+* ℂ}
    {ψ : R →+* A} (t : SFT.Cart (Sp.map ψ) Z (model a).sft)

/-- Read the chart on the prescribed fibre, with the original coordinates
of the immersion. The projective target need not be smooth. -/
theorem finite_fibre_chart [IsProjective C.π] [Smooth V.π] [IsAffine V.X]
    (q : C ⟶ Z) (j : V ⟶ C) [IsOpenImmersion j.hom]
    (x y : Γ(V.X, ⊤)) {s : (Sp A).pt ℂ}
    (hσ : (Sp.map σ).pt (Sp.pt (RingHom.id ℂ)) = s)
    (view : Z.pt s → (PSpace (Fin 3)).pt ℂ)
    (hv : ∀ z : Z.pt s, (model a).j.pt (t.hom.pt z.val) = view z)
    (read : ∀ v : V.pt s, PSpace.Rep (view ((j ≫ q).an s v))
      ![v.val.evalΓ y, 1, v.val.evalΓ x])
    (hit : ∀ (w : C.pt s) (z : Fin 2 → ℂ),
      PSpace.Rep (view (q.an s w)) ![z 1, 1, z 0] → ∃ v, j.an s v = w) :
    let α := Sp.map σ
    let τ := (SFT.cart V α).hom.appTop.hom
    (eval₂Hom (Sp.adj (V.baseChange α).π) ![τ x, τ y]).Finite := by
  intro α τ
  let cv := SFT.cart V α
  let cc := SFT.cart C α
  let cz := SFT.cart Z α
  let T := (cz.comp t).cast (Sp.map_comp σ ψ).symm
  have : IsProjective (C.baseChange α).π := IsProjective.of_isPullback cc.pb inferInstance
  have : IsProper (C.baseChange α).π := IsProjective.isProper _
  have : IsAffine (V.baseChange α).X := IsAffine.of_isPullback cv.pb
  have : Smooth (V.baseChange α).π := cv.smooth_π
  have : AlgebraicGeometry.IsReduced (V.baseChange α).X := Smooth.isReduced (V.baseChange α).π
  have : IsOpenImmersion (j.baseChange α).hom :=
    MorphismProperty.of_isPullback (SFT.comm_baseChange j α).pb inferInstance
  let ev := cv.ptEquiv' hσ
  let ec := cc.ptEquiv' hσ
  have square (v : (V.baseChange α).ratPt) :
      ec ((j.baseChange α).pt v) = j.an s (ev v) := by
    have h := congrArg Subtype.val ((SFT.comm_baseChange j α).pt v)
    exact Subtype.ext h
  have eq (w : (C.baseChange α).ratPt) :
      (model a).j.pt (T.hom.pt ((q.baseChange α).pt w).val) = view (q.an s (ec w)) := by
    rw [← hv]
    dsimp only [T, SFT.Cart.cast_hom, SFT.Cart.comp_hom]
    rw [Scheme.pt.pt_comp]
    have e := congrArg Subtype.val ((SFT.comm_baseChange q α).pt w)
    exact congrArg (fun z => (model a).j.pt (t.hom.pt z)) e
  refine finite_projection_chart a T (q.baseChange α) (j.baseChange α) (τ x) (τ y) ?_ ?_
  · intro v
    rw [eq, square]
    have h := read (ev v)
    rw [SFT.comp_an, ContinuousMap.comp_apply] at h
    exact h
  · intro w z hw
    rw [eq] at hw
    obtain ⟨v, he⟩ := hit (ec w) z hw
    refine ⟨ev.symm v, ec.injective ?_⟩
    rw [square, ev.apply_symm_apply]
    exact he

end SectionConjecture.LogBound.PlaneAnchor.Relative
