import SectionConjecture.LogBound.TraceCharts.TargetEvaluation
import SectionConjecture.AbelianVarieties.ChartMap

/-!
# Keeping the projected point of a labelled centre

Trmark 437–462. Finite descent on the open keeps the projection
to the variety over the number field, even when the embeddings of
the algebraic closure on the two sides differ.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV CategoryTheory AlgebraicGeometry Limits OAI.NumberTheory.Transcendence
open Projection Projection.Geometry Vertical Trace TraceRows AV Counterexample.Coordinates

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p) (O : OriginChart (target P))

local notation "π₀" => pullback.fst P.A.sch.hom (ground P)

/-- A finite test on the source chart suffices for the cartesian projection. -/
theorem projection_tests
    (h : ∀ {F R : Type} [Field F] [CommRing R] [Algebra F R]
      {A : AbVar F} (x : A.Point R),
      ∃ s : Finset R, ∀ {K : Type} [Field K] [Algebra F K] (u v : R →ₐ[F] K),
        (∀ a ∈ s, u a = v a) → A.map u x = A.map v x) :
    ∃ t : Finset O.R, ∀ {K : Type} [Field K] (u v : O.R →+* K),
      (u.comp (algebraMap k O.R)).comp P.incl =
        (v.comp (algebraMap k O.R)).comp P.incl →
      (∀ a ∈ t, u a = v a) →
      Spec.map (CommRingCat.ofHom u) ≫ O.emb ≫ π₀ =
        Spec.map (CommRingCat.ofHom v) ≫ O.emb ≫ π₀ := by
  let : Algebra P.F O.R := ((algebraMap k O.R).comp P.incl).toAlgebra
  let x : P.A.Point O.R :=
    Additive.ofMul (Over.homMk (O.inclusion.left ≫ π₀) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      change (O.inclusion.left ≫ (target P).sch.hom) ≫ ground P = _
      rw [O.inclusion.w]
      exact (Spec.map_comp (CommRingCat.ofHom P.incl)
        (CommRingCat.ofHom (algebraMap k O.R))).symm))
  obtain ⟨t, ht⟩ := h x
  refine ⟨t, fun {K} _ u v he hu => ?_⟩
  let : Algebra P.F K := (u.comp (algebraMap P.F O.R)).toAlgebra
  let u' : O.R →ₐ[P.F] K := ⟨u, fun _ => rfl⟩
  let v' : O.R →ₐ[P.F] K := ⟨v, fun a => RingHom.congr_fun he.symm a⟩
  exact congrArg (fun q => (Additive.toMul q).left) (ht u' v' hu)

/-- Convert a projection test into equality at two ordinary marked
points, with no choice of complex place in the test itself. -/
theorem projection_eq {K : Type} [Field K]
    {χ ψ : k →+* K} (hχ : χ.comp P.incl = ψ.comp P.incl)
    {x y : O.R →ₐ[k] k} {t : Finset O.R}
    (ht : ∀ (u v : O.R →+* K),
      (u.comp (algebraMap k O.R)).comp P.incl =
        (v.comp (algebraMap k O.R)).comp P.incl →
      (∀ a ∈ t, u a = v a) →
      Spec.map (CommRingCat.ofHom u) ≫ O.emb ≫ π₀ =
        Spec.map (CommRingCat.ofHom v) ≫ O.emb ≫ π₀)
    (he : ∀ a ∈ t, χ (x a) = ψ (y a)) :
    Spec.map (CommRingCat.ofHom χ) ≫ (Additive.toMul (O.point x)).left ≫ π₀ =
      Spec.map (CommRingCat.ofHom ψ) ≫ (Additive.toMul (O.point y)).left ≫ π₀ := by
  have hh : ((χ.comp x.toRingHom).comp (algebraMap k O.R)).comp P.incl =
      ((ψ.comp y.toRingHom).comp (algebraMap k O.R)).comp P.incl := by
    refine RingHom.ext fun a => ?_
    change χ (x (algebraMap k O.R (P.incl a))) = ψ (y (algebraMap k O.R (P.incl a)))
    rw [x.commutes, y.commutes]
    exact RingHom.congr_fun hχ a
  have hz := ht _ _ hh he
  change Spec.map (CommRingCat.ofHom χ) ≫
    (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ O.emb) ≫ π₀ =
    Spec.map (CommRingCat.ofHom ψ) ≫
      (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ O.emb) ≫ π₀
  rw [Category.assoc, Category.assoc (Spec.map (CommRingCat.ofHom y.toRingHom)),
    ← Category.assoc, ← Category.assoc (Spec.map (CommRingCat.ofHom ψ)),
    ← Spec.map_comp, ← Spec.map_comp]
  exact hz

end SectionConjecture.LogBound.TraceCharts
