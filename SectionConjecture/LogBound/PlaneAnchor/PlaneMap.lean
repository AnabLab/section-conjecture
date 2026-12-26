import SectionConjecture.LogBound.PlaneAnchor.PlaneChart

/-!
# Maps of plane charts over a change of base

The coefficient map fixes the time and all free coordinates. It extends
uniquely across the two principal opens, first by inverting the defining
polynomial and then by inverting time. The second map admits a lift to
the marking spaces.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi MvPolynomial

variable {E K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] [FiniteDimensional ℚ K]
    {ι τ : Type} {S : AffineChart E} {B : AffineChart K} {z : ι → S.A}
    {F : MvPolynomial (Option τ) S.A} (P : PlaneChart S z F) (f : Hom B.H S.H)
    (P' : PlaneChart B (f.ψ ∘ z) (MvPolynomial.map f.ψ F))

private lemma exists_planeMap :
    ∃ g : Hom P'.Y.H P.Y.H, ∀ p, g.ψ (P.p p) = P'.p (MvPolynomial.map f.ψ p) := by
  let m : MvPolynomial (Option τ) S.A →+* P'.Y.A := P'.p.toRingHom.comp (MvPolynomial.map f.ψ)
  have hu : IsUnit (m F) := by
    let := P'.p.toRingHom.toAlgebra
    have := P'.away
    exact IsLocalization.Away.algebraMap_isUnit (S := P'.Y.A) (MvPolynomial.map f.ψ F)
  let := P.p.toRingHom.toAlgebra
  have := P.away
  let g : P.Y.A →+* P'.Y.A := IsLocalization.Away.lift F hu
  have hg (p) : g (P.p p) = P'.p (MvPolynomial.map f.ψ p) := IsLocalization.Away.lift_eq F hu p
  refine ⟨⟨g, f.le, fun r => ?_⟩, hg⟩
  change g (algebraMap E P.Y.A r) = algebraMap K P'.Y.A (IntermediateField.inclusion f.le r)
  rw [← P.p.commutes, ← P'.p.commutes, hg,
    IsScalarTower.algebraMap_apply E S.A (MvPolynomial (Option τ) S.A),
    IsScalarTower.algebraMap_apply K B.A (MvPolynomial (Option τ) B.A)]
  exact congrArg P'.p ((map_C f.ψ _).trans (congrArg C (f.comm r)))

/-- Extend the coefficient map to the principal open of the plane chart. -/
def planeMap : Hom P'.Y.H P.Y.H := (exists_planeMap P f P').choose

lemma planeMap_p (p : MvPolynomial (Option τ) S.A) :
    (planeMap P f P').ψ (P.p p) = P'.p (MvPolynomial.map f.ψ p) :=
  (exists_planeMap P f P').choose_spec p

lemma planeMap_unique (g : Hom P'.Y.H P.Y.H)
    (hg : ∀ p, g.ψ (P.p p) = P'.p (MvPolynomial.map f.ψ p)) :
    g = planeMap P f P' := by
  let := P.p.toRingHom.toAlgebra
  have := P.away
  apply Hom.ext
  apply IsLocalization.ringHom_ext (Submonoid.powers F)
  exact RingHom.ext fun p => (hg p).trans (planeMap_p P f P' p).symm

/-- The time coordinate and every free slot are unchanged. -/
lemma planeMap_X (i : Option τ) : (planeMap P f P').ψ (P.p (X i)) = P'.p (X i) := by
  rw [planeMap_p, map_X]

/-- The plane map lies over the specified morphism of bases. -/
lemma planeMap_x : P.x.comp (planeMap P f P') = f.comp P'.x := by
  refine Hom.ext (RingHom.ext fun a => ?_)
  change (planeMap P f P').ψ (P.x.ψ a) = P'.x.ψ (f.ψ a)
  rw [P.coeff, P'.coeff, planeMap_p, map_C]

private lemma exists_planeStarMap :
    ∃ g : Hom P'.star.U.H P.star.U.H, P.star.loc.comp g = (planeMap P f P').comp P'.star.loc := by
  apply P.star.factor
  change IsUnit (P'.star.loc.ψ ((planeMap P f P').ψ (P.p (X none))))
  rw [planeMap_X]
  let := P'.star.loc.ψ.toAlgebra
  have := P'.star.inlet.away
  exact IsLocalization.Away.algebraMap_isUnit (S := P'.star.U.A) (P'.p (X none))

/-- Restrict the plane map to the locus where time is invertible. -/
def planeStarMap : Hom P'.star.U.H P.star.U.H := (exists_planeStarMap P f P').choose

lemma planeStarMap_loc :
    P.star.loc.comp (planeStarMap P f P') = (planeMap P f P').comp P'.star.loc :=
  (exists_planeStarMap P f P').choose_spec

lemma planeStarMap_p (p : MvPolynomial (Option τ) S.A) :
    (planeStarMap P f P').ψ (P.star.loc.ψ (P.p p)) =
      P'.star.loc.ψ (P'.p (MvPolynomial.map f.ψ p)) := by
  rw [← planeMap_p]
  exact RingHom.congr_fun (congrArg Hom.ψ (planeStarMap_loc P f P')) _

/-- A continuous lift of the punctured plane map to the marking spaces. -/
def planePass : Pass P'.star.U.H P.star.U.H :=
  let g := planeStarMap P f P'
  let q := g.exists_pass.choose
  ⟨g, q.lift, fun s => (q.loc_lift s).trans
    (congrArg (fun h => Hom.pt h (P'.star.U.H.loc s)) g.exists_pass.choose_spec)⟩

@[simp] lemma planePass_toHom : (planePass P f P').toHom = planeStarMap P f P' := rfl

lemma planePass_p (p : MvPolynomial (Option τ) S.A) :
    (planePass P f P').ψ (P.star.loc.ψ (P.p p)) =
      P'.star.loc.ψ (P'.p (MvPolynomial.map f.ψ p)) :=
  planeStarMap_p P f P' p

end SectionConjecture.LogBound.PlaneAnchor
