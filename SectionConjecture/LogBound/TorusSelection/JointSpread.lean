import SectionConjecture.LogBound.TorusSelection.JointRequests
import SectionConjecture.LogBound.TorusSelection.JointDesks

/-!
# One seed spread for the original plans of all horizontal systems

Trmark 153–211 and 372–379. Tag every requested occurrence of the live
plans of the horizontal systems, then choose one centre, one spread, one
injection of the desk ring and one family of desk marks for all of them
(`ordinary_seed_joint`). Adjoin the same systems on that very spread
(`Horizontal.Sources.on_spread`). The placement is the one given by these
marks, so the reading concerns the desk evaluation of the seed source.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts TorusExpansion

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {K : Type} [Field K] [CharZero K] [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  {σ : k →+* ℂ} {ε : ℝ}

open FlagRealization FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

attribute [local instance] Clarity.holds

namespace Horizontal.Sources

variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : MarkedSystems.Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}
  {ι : Type} [Finite ι]

set_option maxHeartbeats 400000 in
/-- **One spread for the original plans of all horizontal systems.** Apply the
joint seed producer to the live plans of `A`, keeping every requested occurrence.
The injection `δ` and the desk marks `marks` of that spread give the placement,
and `on_spread` then gives the translated cover, the realization of all systems,
the arc chart, Prefix and the reading on exactly these data. -/
theorem joint_spread (A : Sources (Ordinary.admissible d Bt.selection) Ed ι) (a : U.At 0)
    (n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    {K₁ : Type} [Field K₁] [Algebra K K₁] [FiniteDimensional K K₁]
    (δ₀ : Ed.1.A →+* K₁) (e₁ : K₁ →+* ℂ)
    (he : e₁.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e₁.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (ts : ι → Finset Ed.1.A) (hts : ∀ t, ∀ h ∈ ts t, h ≠ 0) (hε : 0 < ε) :
    let q := fun t => Ordinary.requests.{0, 0} (A.s t).plan (A.s t).allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (B : Centre U (2 * p) K L) (hB : Nonempty B.Fibre),
      FiniteDimensional K L ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y n).val - 1) ∧
      ∃ S : SeedSpread B σ, letI : TopologicalSpace B.Fibre := ⊥;
        ∃ (Ac : S.Actual) (occ : S.Λ ≃ Σ t, Σ c, (q t c).Slot),
          let req := fun x => (q (occ x).1 (occ x).2.1).ask (occ x).2.2
          ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
            (mk : ∀ t j, LegendreBlock.Marking (Ac.P t j) (S.C₀ t).W)
            (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j) (req x).Y.V
              (carr x).left (carr x).right)
            (marks : B.Fibre → (Ed.1 : Hall).Mark),
            Function.Bijective S.kind ∧ Function.Injective δ ∧
            B.M.e.comp δ = (algebraMap K₁ L).comp δ₀ ∧ (∀ t, ∀ h ∈ ts t, IsUnit (δ h)) ∧
            S.Marked Ac req carr mk diag ∧ S.Central req carr δ ∧
            ∃ desk : S.DeskMarked req carr δ marks,
              let line := atDesk σ Ed.1 δ
              let place := placement (J := Ed.1) δ hB.some (Ed.1.loc (marks hB.some)) (desk.1 _)
              ∃ (depth : S.Seed → ℕ)
                (boxes : ∀ t, PathBoxes (S.routes t).path (S.routes t).patches ε (depth t + 2)),
                let input := (S.input depth boxes).withDesks line ι
                let baseSystems := S.systems depth boxes
                let allSystems := A.systems place baseSystems
                ∃ r : input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ,
                  input.Translated σ n r ∧
                  ∃ (R : allSystems.Realization r) (C : ArcChart l (fun g : e.Y => g.val)),
                    (∀ (base : StageAt e → FI) (budget : StageAt e → ℕ)
                        (energy bound extra : StageAt e → ℝ),
                      Prefix (PrefixChart input σ n allSystems r C base budget energy bound
                        extra)) ∧
                    ∀ g : k ≃+* k, A.Fixed place baseSystems R g →
                      ∃ φ : ℂ ≃+* ℂ, φ.toRingHom.comp σ = σ.comp g.toRingHom ∧
                        A.Reads place baseSystems R g marks φ := by
  intro q
  obtain ⟨L, iL, iKL, iK₁L, iT, B, fd, hB, card, hi, S, Ac, occ, carr, δ, mk, diag, marks,
    bij, inj, comp, units, marked, central, desk⟩ :=
    ordinary_seed_joint a n δ₀ e₁ he hδ₀ A.s ts hts
  exact ⟨L, iL, iKL, iK₁L, iT, B, hB, fd, card, hi, S, Ac, occ, carr, δ, mk, diag, marks,
    bij, inj, comp, units, marked, central, desk, A.on_spread S hi hB hε δ marks desk.1⟩

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
