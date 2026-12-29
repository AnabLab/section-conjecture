import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.AffineModel
import OAI.NumberTheory.Transcendence.Fields.TopAuto
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtFieldPath
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathAction

/-!
# Routes as field automorphisms followed by analytic paths

An étale route between two complex points of a marked affine base `S` is, up to profinite
completion, an automorphism of `ℂ` that fixes the field of definition `S.E`, followed by an
analytic path. This is C2.16 of the curve construction planned on issue #2721.

* `RouteColor.exists_path_eq`: every étale loop of `Spec ℚ` at `ℂ` comes from an automorphism
  of `ℂ`.
* `RouteColor.fixes_field`: if this loop is the color of a route of `S`, then the automorphism
  fixes `S.E`.
* `realize_color`: a route has the color of some field automorphism, applied to its source.
* `via_sail`: a closed condition on routes may be tested on a field automorphism followed by one
  analytic path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.Route

namespace RouteColor

open AlgebraicGeometry Curves.Paths

/-- The geometric point of `Spec ℚ` given by the algebraic numbers inside `ℂ`. -/
abbrev algebraicPoint : (EtSite (Sp ℚ)).pt := ⟨⟨qbar⟩, Sp.map (algebraMap ℚ qbar)⟩

/-- The inclusion of the algebraic numbers, as an embedding of geometric points of `Spec ℚ`. -/
abbrev enter : EtEmbedding algebraicPoint (Arch.toGeomPt q) := .rat (algebraMap qbar ℂ)

/-- The embedding of geometric points of `Spec ℚ` given by an automorphism of `ℂ`. -/
abbrev auto (σ : ℂ ≃ₐ[ℚ] ℂ) : EtEmbedding (Arch.toGeomPt q) (Arch.toGeomPt q) :=
  .rat σ.toAlgHom.toRingHom

/-- Every étale loop of `Spec ℚ` based at `ℂ` is the path of an automorphism of `ℂ`: transport
the loop to the algebraic numbers and extend the automorphism found there. -/
theorem exists_path_eq (c : Color) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, (auto σ).path = c := by
  let g := (enter.path.trans c).trans enter.path.symm
  obtain ⟨σ, hσ⟩ := Fields.exists_extend_qbar (EtEmbedding.fundamental algebraicPoint g)
  refine ⟨σ, Site.FPath.trans_left_injective enter.path ?_⟩
  have e : (auto σ).comp enter =
      enter.comp (EtEmbedding.ofGal algebraicPoint (EtEmbedding.fundamental _ g)) :=
    EtEmbedding.ext (RingHom.ext hσ)
  change enter.path.trans (auto σ).path = enter.path.trans c
  rw [← EtEmbedding.comp_path, e, EtEmbedding.comp_path, EtEmbedding.path_fundamental,
    Site.FPath.trans_assoc, Site.FPath.symm_trans, Site.FPath.trans_refl]

/-- An automorphism of `ℂ` whose path is the color of a route of `S` fixes the field of definition
of `S`: the route carries the inclusion `S.E → ℂ`, a solution of the finite étale `ℚ`-algebra
`S.E` that extends to the structure of `S.A`, to itself. -/
theorem fixes_field (S : Hall) {x y : S.Pt} (r : S.Route x y) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hσ : (auto σ).path = color (base S) r) (e : S.E) : σ e = e := by
  have : Algebra.Etale ℚ S.E :=
    { formallyEtale := Algebra.FormallyEtale.of_isSeparable ℚ S.E
      finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  let a : Sol (algebraMap ℚ ℂ) S.E := ⟨algebraMap S.E ℂ, fun _ => rfl⟩
  let b : Sol x.toRingHom S.A := ⟨x.toRingHom, fun _ => rfl⟩
  have h := EtalePathAction.natural (algebraMap ℚ S.A) (x := algebraMap ℚ ℂ)
    (y := algebraMap ℚ ℂ) (u := x.toRingHom) (v := y.toRingHom)
    (Subsingleton.elim ..) (Subsingleton.elim ..) (algebraMap S.E S.A)
    (Subsingleton.elim ..) r a b (RingHom.ext fun t => (x.commutes t).symm)
  have k := EtalePathAction.sol_field (auto σ) a
  rw [hσ] at k
  have l := h.trans (congrArg (RingHom.comp · _) (EtalePathAction.self r b))
  exact (DFunLike.congr_fun (k.symm.trans l) e).trans (y.commutes e)

/-- The color of the path of a field automorphism is the path of that automorphism. -/
theorem color_via (S : Hall) {x z : S.Pt} (σ : ℂ ≃ₐ[ℚ] ℂ) (h : ∀ a, σ (x a) = z a) :
    color (base S) (S.via (x := x) (y := z) σ.toAlgHom.toRingHom h) = (auto σ).path :=
  mapEtalePath_embedding _ _ _ _ _ rfl

end RouteColor

/-- Lift the arithmetic part of a route while allowing its intermediate
endpoint to move. -/
theorem realize_color (S : Hall) {x y : S.Pt} (r : S.Route x y) :
    ∃ (z : S.Pt) (σ : ℂ ≃ₐ[ℚ] ℂ) (h : ∀ a, σ (x a) = z a),
      color (base S) (S.via (x := x) (y := z) σ.toAlgHom.toRingHom h) =
        color (base S) r := by
  obtain ⟨σ, hσ⟩ := RouteColor.exists_path_eq (color (base S) r)
  refine ⟨⟨(σ.toAlgHom.toRingHom).comp x.toRingHom, fun e => ?_⟩, σ, fun _ => rfl,
    (RouteColor.color_via S σ _).trans hσ⟩
  exact (congrArg σ (x.commutes e)).trans (RouteColor.fixes_field S r σ hσ e)

/-- A closed test can be checked just on an embedding followed by
one analytic leg. -/
theorem via_sail (S : Hall) {x y : S.Pt}
    (P : S.Route x y → Prop) (hc : IsClosed {r | P r})
    (test : ∀ (z : S.Pt) (σ : ℂ ≃ₐ[ℚ] ℂ) (h : ∀ a, σ (x a) = z a)
      (p : Path.Homotopic.Quotient z y),
      P ((S.via (x := x) (y := z) σ.toAlgHom.toRingHom h).trans (S.sail p))) :
    ∀ r, P r := by
  intro r
  obtain ⟨z, σ, h, hr⟩ := realize_color S r
  let s := S.via (x := x) (y := z) σ.toAlgHom.toRingHom h
  have hs : color (base S) (s.symm.trans r) = 1 := by
    rw [color_trans, color_symm, hr, mul_inv_cancel]
  obtain ⟨p, hp⟩ := (mem_range_sail S _).mpr hs
  have main (p : Curves.ProPath z y) : P (s.trans (sail S p)) := by
    induction p using Curves.ProPath.induction with
    | closed =>
      exact hc.preimage (Site.FPath.continuous_trans.comp
        (continuous_const.prodMk (continuous_sail S)))
    | of p => rw [sail_of]; exact test z σ h p
  have := main p
  rwa [hp, Site.FPath.trans_symm_assoc] at this

end SectionConjecture.LogBound.PlaneAnchor.Transport
