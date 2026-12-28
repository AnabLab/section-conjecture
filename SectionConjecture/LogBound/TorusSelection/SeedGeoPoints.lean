import SectionConjecture.LogBound.TorusSelection.SeedSource

/-!
# The points of the original halls over the fibre

Doubt 13 (#3672), the points part of step 6 (`SeedBase.Geo`) of `ordinary_seed_algebraic`
(#4501), in the split of #3672 comment 8138153287. For any path-free seed data `S`, every point
`u` of the fibre gives a point of the original hall `S.J₀ t` through `σ ∘ u ∘ S.spec t ∘ S.ψ t`.
On the constants of the hall, `S.ψ t` is a constant of the line chart (`SeedBase.const`), which
`S.spec t` reads at `X = 0` (`SeedBase.spec_lift`). The point `u` lies over the centre, where
the constant `a` of the chart takes the value `a`, and `σ a` is the given constant.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

namespace SeedBase

/-- **The points of the original halls** (the third part of `SeedBase.Geo`): for every seed
`t` and every point `u` of the fibre, `σ ∘ u ∘ S.spec t ∘ S.ψ t` is a point of the hall
`S.J₀ t`, that is, it restricts to the inclusion of the constants `(S.J₀ t).E` into `ℂ`. -/
theorem exists_point (S : SeedBase B σ) (t : S.Seed) (u : B.Fibre) :
    ∃ P : (S.J₀ t).Pt, P.toRingHom = σ.comp (u.toRingHom.comp ((S.spec t).comp (S.ψ t))) := by
  refine ⟨⟨σ.comp (u.toRingHom.comp ((S.spec t).comp (S.ψ t))), fun x => ?_⟩, rfl⟩
  obtain ⟨a, ha, hψ⟩ := S.const t x
  change σ (u.toRingHom (S.spec t (S.ψ t (algebraMap (S.J₀ t).E (S.J₀ t).A x)))) = _
  rw [hψ, ← RingHom.comp_apply (S.spec t) (S.lift t), S.spec_lift t,
    Polynomial.coe_evalRingHom, Polynomial.eval_C]
  change σ (u.toRingHom (algebraMap (Localization.Away B.chart.h) B.ring
    (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away B.chart.h))
      (fun i => (B.chart.y i).val) (MvPolynomial.C a)))) = _
  rw [MvPolynomial.eval₂Hom_C, u.commutes']
  exact (congrArg σ (B.chart.centre.commutes a)).trans ha

end SeedBase
end
end SectionConjecture.LogBound.TorusSelection.Coverage
