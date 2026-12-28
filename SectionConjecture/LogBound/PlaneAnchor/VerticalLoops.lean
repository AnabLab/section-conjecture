import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Paths
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Variety
import OAI.AlgebraicGeometry.ZilberPink.AG.AffineZ
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
import OAI.AlgebraicGeometry.ZilberPink.AG.Prod
import OAI.AlgebraicGeometry.ZilberPink.AG.Scalar
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PrincipalOpen

/-!
# Loops in a vertical chart

Prefix piece III, the `both` input of `rotation_witnesses_of_detect` (part of #2920). A vertical
fibre of the plane pencil is homeomorphic to a principal open `{Q ≠ 0}` in the product of
the coefficient space and the line (`PlaneSmoothing.vertical`). Loops in a Zariski open of a
smooth variety reach every class of loops of the variety (`OpenImm.paths_surjective`), so
any pair of loops in the two factors comes from one loop in the vertical fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.VerticalLoops

open OAI.AlgebraicGeometry.ZilberPink AG _root_.AlgebraicGeometry

/-- Casting both paths of a homotopy along the same endpoint equalities keeps it. -/
theorem homotopic_cast {T : Type} [TopologicalSpace T] {x y x' y' : T} {p q : Path x y}
    (hx : x' = x) (hy : y' = y) (h : p.Homotopic q) :
    (p.cast hx hy).Homotopic (q.cast hx hy) := by
  subst hx
  subst hy
  exact h

/-- In a Zariski open `U` of a product of smooth varieties, read through a homeomorphism
`e : W ≃ₜ U` with coordinates `f` and `g`, every loop `a p a⁻¹` in the first factor together
with every loop `q` in the second is the image of one loop in `W`. -/
theorem exists_loop_of_zo {X Y W : Type} [Var X] [Var Y] [TopologicalSpace W]
    [Smooth (model X).π] [Smooth (model Y).π]
    {U : Set (X × Y)} (hU : ZO U) (e : W ≃ₜ U) (f : C(W, X)) (g : C(W, Y))
    (he : ∀ w, (e w).val = (f w, g w)) (b : W) {t : X} (a : Path (f b) t)
    (p : Path t t) (q : Path (g b) (g b)) :
    ∃ v : Path b b, (v.map f.continuous).Homotopic ((a.trans p).trans a.symm) ∧
      (v.map g.continuous).Homotopic (((Path.refl _).trans q).trans (Path.refl _).symm) := by
  have : Smooth (model (X × Y)).π := smooth_prod inferInstance inferInstance
  let r : Path (f b, g b) (f b, g b) :=
    ((a.trans p).trans a.symm).prod (((Path.refl _).trans q).trans (Path.refl _).symm)
  have hb := he b
  have : Fact (ZLC U) := ⟨hU.zlc⟩
  obtain ⟨⟨c⟩, hc⟩ := hU.openImm_val.paths_surjective (e b) (e b) (.mk (r.cast hb hb))
  have hc' := Path.Homotopic.Quotient.eq.mp hc
  have hs : e.symm (e b) = b := e.symm_apply_apply b
  have h₁ : f b = (e b).val.1 := (congrArg Prod.fst hb).symm
  have h₂ : g b = (e b).val.2 := (congrArg Prod.snd hb).symm
  have pt (u : U) : u.val = (f (e.symm u), g (e.symm u)) := by
    rw [← he, e.apply_symm_apply]
  refine ⟨(c.map e.symm.continuous).cast hs.symm hs.symm, ?_, ?_⟩
  · have F := homotopic_cast h₁ h₁ (hc'.map ⟨Prod.fst, continuous_fst⟩)
    convert F using 1
    · ext u
      exact (congrArg Prod.fst (pt (c u))).symm
    · ext u
      rfl
  · have G := homotopic_cast h₂ h₂ (hc'.map ⟨Prod.snd, continuous_snd⟩)
    convert G using 1
    · ext u
      exact (congrArg Prod.snd (pt (c u))).symm
    · ext u
      rfl

/-- The nonvanishing set of a polynomial in regular coordinates is Zariski open. -/
theorem zo_eval {X : Type} [Var X] {κ : Type} (v : X → κ → ℂ)
    (hv : ∀ i, Morph fun x => v x i) (Q : MvPolynomial κ ℂ) :
    ZO {x | MvPolynomial.eval (v x) Q ≠ 0} :=
  Morph.zo_nz (Morph.eval₂Hom hv (RingHom.id ℂ) Q)

section Plain

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {τ : Type} [Finite τ]
  (A : Plain E τ)

/-- The points of a principal open are a variety. Instance search does not see through
`Plain.H`, as for `Jacobi.Affine`. -/
@[reducible] def varPt : Var A.H.Pt := AG.instVarPt A.H

attribute [local instance] varPt

/-- The coefficient variety is smooth. -/
theorem smooth_pt : Smooth (model A.H.Pt).π :=
  (fun H : OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Hall =>
    (inferInstance : Smooth (model H.Pt).π)) A.H

/-- The coordinates of a principal open of affine space are regular. -/
theorem morph_coord (i : τ) : Morph fun s : A.H.Pt => A.coord s i :=
  morph_hall A.H (A.X i)

end Plain

end SectionConjecture.LogBound.PlaneAnchor.VerticalLoops
