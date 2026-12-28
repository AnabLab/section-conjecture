import SectionConjecture.LogBound.TraceCharts.RebasePeriod

/-!
# Agreement over the whole localized base

The period parameter is unchanged. Every value on the principal
open transforms by the same endomorphism before the graph levels
are introduced.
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

local notation "R₁" d => Localization.Away d

/-- Test a period reading by the original projection and scalar
identity, and get the new reading on all fractions. -/
theorem rebase_localized {d : O.R}
    (f : (R₁ d) ≃+* (R₁ d))
    (g : k ≃+* k) (hf : ∀ c, f (algebraMap k (R₁ d) c) = algebraMap k (R₁ d) (g.symm c))
    {s : Finset O.R} (hs : ∀ a ∈ s, f (algebraMap O.R (R₁ d) a) = algebraMap O.R (R₁ d) a)
    (ht : ∀ (u u' : O.R →+* ℂ),
      (u.comp (algebraMap k O.R)).comp P.incl =
        (u'.comp (algebraMap k O.R)).comp P.incl →
      (∀ a ∈ s, u a = u' a) →
      Spec.map (CommRingCat.ofHom u) ≫ O.emb ≫ π₀ =
        Spec.map (CommRingCat.ofHom u') ≫ O.emb ≫ π₀)
    (g₀ : ∀ c, g (P.incl c) = P.incl c)
    (r r' : (R₁ d) →+* ℂ)
    (χ : k →+* ℂ) (hχ : χ = (algebraMap k ℂ).comp g.toRingHom)
    (hχ₀ : χ.comp P.incl = algebraMap P.F ℂ)
    (hr : letI := χ.toAlgebra
          have hχ' : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ := hχ₀
          let b := pointAt hχ' (targetCart P) ℓ v
          (schemePt b).support ∈ O.emb.opensRange ∧ r.comp (algebraMap O.R (R₁ d)) =
            chartValue O b)
    (hr' : r'.comp (algebraMap O.R (R₁ d)) = chartValue O w) :
    r.comp f.toRingHom = r' := by
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  rw [hr']
  refine rebase_period P O hi ℓ v f f (fun _ => rfl) g hf hs ht r ?_ g₀ ?_
  · let := χ.toAlgebra
    intro c
    change r (algebraMap k (R₁ d) c) = _
    rw [IsScalarTower.algebraMap_apply k O.R (R₁ d)]
    exact (RingHom.congr_fun hr.2 _).trans
      ((RingHom.congr_fun (chartValue_comp O _) c).trans (RingHom.congr_fun hχ c))
  · let := χ.toAlgebra
    change Spec.map (CommRingCat.ofHom (r.comp (algebraMap O.R (R₁ d)))) ≫ O.emb ≫ π₀ =
      (y).val.hom
    rw [hr.2]
    exact chartValue_projection P O hχ₀ ℓ v hr.1

variable {m N : ℕ} {V : Vertical.Universal (target P) m} {U : TorusCharts.ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin m) U.C.R) K] [Algebra K L]
  {B : TorusCharts.Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {s₁ : V.family.Normalized O} {ι : Type} {z : ι → O.R} {σ : k →+* ℂ} {C : D.OnCover s₁ z σ}
  {Λ : Trace.Basis n} {S : Set (Space n)} (ev₁ ev : Evaluation C Λ S)
  {x₀ : Space n} (hx : x₀ ∈ S)

/-- The same change of the localization works at every parameter
of the period region. It is independent of the chosen base point. -/
theorem rebase_evaluation
    (f : (R₁ C.P.d) ≃+* (R₁ C.P.d))
    (g : k ≃+* k) (hf : ∀ c, f (algebraMap k (R₁ C.P.d) c) = algebraMap k (R₁ C.P.d) (g.symm c))
    {s : Finset O.R} (hs : ∀ a ∈ s, f (algebraMap O.R (R₁ C.P.d) a) = algebraMap O.R (R₁ C.P.d) a)
    (ht : ∀ (u u' : O.R →+* ℂ),
      (u.comp (algebraMap k O.R)).comp P.incl =
        (u'.comp (algebraMap k O.R)).comp P.incl →
      (∀ a ∈ s, u a = u' a) →
      Spec.map (CommRingCat.ofHom u) ≫ O.emb ≫ π₀ =
        Spec.map (CommRingCat.ofHom u') ≫ O.emb ≫ π₀)
    (g₀ : ∀ c, g (P.incl c) = P.incl c)
    (χ : k →+* ℂ) (hχ : χ = (algebraMap k ℂ).comp g.toRingHom)
    (hχ₀ : χ.comp P.incl = algebraMap P.F ℂ)
    (hE₁ : letI := χ.toAlgebra
           have hχ' : (algebraMap k ℂ).comp P.incl = algebraMap P.F ℂ := hχ₀
           ∀ v ∈ S,
             let b := pointAt hχ' (targetCart P) ℓ v
             (schemePt b).support ∈ O.emb.opensRange ∧ ev₁.u v = chartValue O b)
    (hE : ∀ v ∈ S, ev.u v = chartValue O (pointAt hi (targetCart P) ℓ v)) :
    ∀ v ∈ S, (ev₁.ρ hx v).comp f.toRingHom = ev.ρ hx v := by
  intro v hv
  have atSite (e : Evaluation C Λ S) :
      (e.ρ hx v).comp (algebraMap O.R (R₁ C.P.d)) = e.u v := by
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply, e.ρ_algebraMap, e.site_of_mem hv]
  refine rebase_localized P O hi ℓ v f g hf hs ht g₀ _ _ χ hχ hχ₀ ?_
    ((atSite ev).trans (hE v hv))
  exact ⟨(hE₁ v hv).1, (atSite ev₁).trans (hE₁ v hv).2⟩

end SectionConjecture.LogBound.TraceCharts
