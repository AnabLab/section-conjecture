import SectionConjecture.LogBound.TraceCharts.ProjectionTests

/-!
# Reading a period path with a common scalar embedding

Trmark 437–462. The chart value is characterized by its projection
and its action on the constants. Changing the latter while preserving
the projection therefore moves the reading to the required period
path, with no change to the analytic parameter.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open SAV CategoryTheory AlgebraicGeometry Limits OAI.NumberTheory.Transcendence
open Projection Projection.Geometry Vertical Trace TraceRows AV Counterexample.Coordinates

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p) (O : OriginChart (target P))

local notation "π₀" => pullback.fst P.A.sch.hom (ground P)

variable [Algebra P.F ℂ] [Algebra k ℂ]
  (hi : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ)
  {n : ℕ} (ℓ : Space n ≃ₗ[ℂ] (model P.A).Lie (Vertical.base P.F ℂ))
  (v : Space n)

local notation "y" => AGp.exp (model P.A) (Vertical.base P.F ℂ) (ℓ v)
local notation "w" => pointAt hi (targetCart P) ℓ v

/-- A chart reading over the period point projects to the given
absolute exponential. -/
theorem chartValue_projection (hin : (schemePt w).support ∈ O.emb.opensRange) :
    Spec.map (CommRingCat.ofHom (chartValue O w)) ≫ O.emb ≫ π₀ = (y).val.hom := by
  obtain ⟨f, hf⟩ := (O.exists_point_iff _).mpr hin
  have hh : (targetCart P).hom.pt (schemePt w) = (y).val := by
    let t := AGp.cartAlong (model P.A) (targetCart P)
    change t.alg.hom.pt (((t.pt (base_over hi)).symm y).val) = (y).val
    rw [← t.pt_val (base_over hi), AddEquiv.apply_symm_apply]
  rw [← hf] at hh ⊢
  rw [chartValue_point, ← Category.assoc]
  exact congrArg Scheme.pt.hom hh

/-- Conversely a point on the chart is identified by this projection
and the choice of constants. -/
theorem chartValue_of_projection (u : O.R →+* ℂ)
    (hu : u.comp (algebraMap k O.R) = algebraMap k ℂ)
    (hp : Spec.map (CommRingCat.ofHom u) ≫ O.emb ≫ π₀ = (y).val.hom) :
    u = chartValue O w := by
  let f : O.R →ₐ[k] ℂ := ⟨u, fun c => RingHom.congr_fun hu c⟩
  have he : O.point f = w := by
    let t := AGp.cartAlong (model P.A) (targetCart P)
    apply (points (target P) ℂ).eq_symm_apply.mpr
    apply (t.pt (base_over hi)).eq_symm_apply.mpr
    apply AGp.pt.ext
    refine (t.pt_val (base_over hi) (points (target P) ℂ (O.point f))).trans ?_
    rw [← Category.assoc] at hp
    exact Scheme.pt.ext hp
  rw [← he, chartValue_point]

local notation "R₁" d => Localization.Away d

/-- Apply the comparison on functions to any map on the translated
cover. In particular the same functions suffice on the whole germ. -/
theorem rebase_period {d : O.R} {E : Type} [CommRing E] [Algebra (R₁ d) E]
    (f : (R₁ d) ≃+* (R₁ d)) (j : E ≃+* E)
    (hj : ∀ a, j (algebraMap (R₁ d) E a) = algebraMap (R₁ d) E (f a))
    (g : k ≃+* k) (hf : ∀ c, f (algebraMap k (R₁ d) c) = algebraMap k (R₁ d) (g.symm c))
    {s : Finset O.R} (hs : ∀ a ∈ s, f (algebraMap O.R (R₁ d) a) = algebraMap O.R (R₁ d) a)
    (ht : ∀ (u u' : O.R →+* ℂ),
      (u.comp (algebraMap k O.R)).comp P.incl =
        (u'.comp (algebraMap k O.R)).comp P.incl →
      (∀ a ∈ s, u a = u' a) →
      Spec.map (CommRingCat.ofHom u) ≫ O.emb ≫ π₀ =
        Spec.map (CommRingCat.ofHom u') ≫ O.emb ≫ π₀)
    (r : E →+* ℂ)
    (hr : ∀ c, r (algebraMap (R₁ d) E (algebraMap k (R₁ d) c)) = algebraMap k ℂ (g c))
    (hg : ∀ c, g (P.incl c) = P.incl c)
    (hp : Spec.map (CommRingCat.ofHom
      ((r.comp (algebraMap (R₁ d) E)).comp (algebraMap O.R (R₁ d)))) ≫
        O.emb ≫ π₀ = (y).val.hom) :
    (((r.comp j.toRingHom).comp (algebraMap (R₁ d) E)).comp (algebraMap O.R (R₁ d))) =
      chartValue O w := by
  let u := (r.comp (algebraMap (R₁ d) E)).comp (algebraMap O.R (R₁ d))
  let u' := ((r.comp j.toRingHom).comp (algebraMap (R₁ d) E)).comp (algebraMap O.R (R₁ d))
  have hu : u.comp (algebraMap k O.R) = (algebraMap k ℂ).comp g.toRingHom := by
    refine RingHom.ext fun c => ?_
    change r (algebraMap (R₁ d) E (algebraMap O.R (R₁ d) (algebraMap k O.R c))) = _
    rw [← IsScalarTower.algebraMap_apply k O.R (R₁ d), hr]
    rfl
  have hu' : u'.comp (algebraMap k O.R) = algebraMap k ℂ := by
    refine RingHom.ext fun c => ?_
    change r (j (algebraMap (R₁ d) E (algebraMap O.R (R₁ d) (algebraMap k O.R c)))) = _
    rw [← IsScalarTower.algebraMap_apply k O.R (R₁ d), hj, hf, hr, g.apply_symm_apply]
  refine chartValue_of_projection P O hi ℓ v u' hu' ((ht u u' ?_ ?_).symm.trans hp)
  · rw [hu, hu']
    exact RingHom.ext fun c => congrArg (algebraMap k ℂ) (hg c)
  · intro a ha
    change r (algebraMap (R₁ d) E (algebraMap O.R (R₁ d) a)) =
      r (j (algebraMap (R₁ d) E (algebraMap O.R (R₁ d) a)))
    rw [hj, hs a ha]

end SectionConjecture.LogBound.TraceCharts
