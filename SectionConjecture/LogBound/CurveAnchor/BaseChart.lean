import SectionConjecture.LogBound.CurveAnchor.AnchorMaps
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Principal shrinking for the Kummer anchor

On an arbitrary smooth base use a principal neighbourhood with étale
coordinates. Injectivity of localization there keeps the specified
unit different from one, even if it specializes to one at some points.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LegendreTest

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients LegendreFamily
open MvPolynomial LegendreBlock

variable {S : Hall}

private theorem charted_away (f : S.A) (a : AffineChart S.E) (p : Hom a.H S)
    (hp : p.Inlet f) (n : ℕ) [Algebra (MvPolynomial (Fin n) S.E) (Localization.Away f)]
    [IsScalarTower S.E (MvPolynomial (Fin n) S.E) (Localization.Away f)]
    [Algebra.IsStandardEtale (MvPolynomial (Fin n) S.E) (Localization.Away f)] :
    ∃ θ : Fin n → a.A, Charted S.E θ := by
  let := p.ψ.toAlgebra
  have := hp.away
  let e := IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) a.A
  let j := e.toAlgHom.toRingHom.comp (algebraMap (MvPolynomial (Fin n) S.E) (Localization.Away f))
  refine ⟨j ∘ X, ?_⟩
  have eq : (aeval (R := S.E) (j ∘ X)).toRingHom = j := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => by simp)
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, j, RingHom.comp_apply]
    change algebraMap S.E a.A r = e (algebraMap (MvPolynomial (Fin n) S.E) _
      (algebraMap S.E (MvPolynomial (Fin n) S.E) r))
    rw [← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply S.E S.A (Localization.Away f),
      e.commutes]
    exact (p.comm r).symm
  rw [Charted,eq]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.mpr inferInstance)
    (RingHom.Etale.of_bijective e.bijective)

/-- Pass to étale coordinates, preserving a nontrivial unit. -/
theorem charted_base (y : S.Aˣ) (hy : y ≠ 1) :
    ∃ (H : Hall) (p : Pass H S) (n : ℕ) (θ : Fin n → H.A),
      p.toHom.Principal ∧ Units.map p.ψ.toMonoidHom y ≠ 1 ∧ Charted H.E θ := by
  obtain ⟨f,hf,n,alg,st,et⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := S.E) (p := (⊥ : Ideal S.A))
  let W : AffineChart S.E := { A := S.A, geometric := S.geometric, a := S.a }
  obtain ⟨a⟩ := AffineChart.away (X := W) (show f ≠ 0 from hf)
  obtain ⟨θ,ht⟩ := charted_away (S := S) f a.U a.loc a.inlet n
  obtain ⟨p,hp⟩ := a.loc.exists_pass
  refine ⟨a.U.H,p,n,θ, hp.symm ▸ a.inlet.principal, ?_, ht⟩
  intro h
  have e : p.ψ y = 1 := congrArg Units.val h
  rw [hp] at e
  let := a.loc.ψ.toAlgebra
  have : Algebra.Etale W.A a.U.A := a.etale
  exact hy (Units.ext (FaithfulSMul.algebraMap_injective W.A a.U.A
    (e.trans (map_one a.loc.ψ).symm)))

/-- A simultaneous choice of all chart and coefficient data. The
retained Legendre model gives the panel, markings and period identity
for both the limit and the arithmetic comparison. -/
theorem anchor_data (y : S.Aˣ) (hy : y ≠ 1) :
    ∃ (H : Hall) (p : Pass H S) (c : H.E) (b : CurveInduction H)
      (f₁ f₂ : Pass b.star.U.H (line H.E).H) (m : Model H.E),
      p.toHom.Principal ∧ c ≠ 0 ∧ c ^ 2 ≠ 1 ∧
      Maps (Units.map p.ψ.toMonoidHom y) c b f₁ f₂ ∧
      (hom m.L f₁ f₂).Good ∧ (hom m.L f₁ f₂).w = 0 ∧
      FlagGeneration.CurveDetection.Rich (hom m.L f₁ f₂).toArithmeticSystem := by
  obtain ⟨H,p,n,θ,hp,ne,ht⟩ := charted_base y hy
  obtain ⟨c,b,f₁,f₂,m,h⟩ := algebraic_data _ ht ne
  exact ⟨H,p,c,b,f₁,f₂,m,hp,h⟩

end SectionConjecture.LogBound.LegendreTest
