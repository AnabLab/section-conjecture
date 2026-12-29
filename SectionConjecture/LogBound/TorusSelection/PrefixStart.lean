import SectionConjecture.LogBound.TorusSelection.PrefixDesk
import SectionConjecture.LogBound.SeedBridge.PrefixAssembly

/-!
# Ordinary seeds from the assembled prefix

Trperiod 1129–1157 and trmark 153–209. Choose one principal family
and keep its refinement order. For each sufficiently fine desk the
same evaluation over a finite extension works for all its live plans.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree Ordinary

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {K : Type} [Field K]
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
  {σ : k →+* ℂ}

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current]

local notation "R" => MvPolynomial (Fin f.π.a) U.C.R

/-- Construct the desk of the original chart before the finite requests. -/
theorem ordinary_prefix [Algebra K ℂ] (a : U.At 0)
    (he : (algebraMap K ℂ).comp ((algebraMap R K).comp (algebraMap k R)) = σ) :
    PrincipalPlans K := by
  refine prefix_desk a he ?_
  intro F _ _ _ _ _ _ _ _ _ _ T pt
  exact SeedBridge.prefix_assembly (V := l.φ.W) (K := F) pt

set_option maxHeartbeats 400000 in
/-- Keep the point over the prescribed embedding and all three markings.
The existence of a live plan is on the same refinement as the evaluation. -/
theorem ordinary_seeds [Algebra K ℂ] (a₀ : U.At 0)
    (he : (algebraMap K ℂ).comp ((algebraMap R K).comp (algebraMap k R)) = σ) :
    ∃ (Kd : IntermediateField ℚ ℂ) (D : Desk Kd), (∀ w : Kd, IsAlgebraic K w.val) ∧
      let d := (⟨D, principal.self D⟩ : Subtype (principal D))
      ∃ (Nd : Generators d) (Bt : Tests Nd),
      ∀ᶠ Ed : Subtype (principal D) in Filter.atTop,
        Nonempty (LivePlan (admissible d Bt.selection) Ed) ∧
    ∃ (K₁ : IntermediateField K ℂ) (_ : FiniteDimensional K K₁) (δ₀ : Ed.1.A →+* K₁),
      Function.Injective δ₀ ∧ (algebraMap K₁ ℂ).comp δ₀ = (Ed.1 : Hall).a.toRingHom ∧
      (algebraMap K₁ ℂ).comp ((algebraMap K K₁).comp
        ((algebraMap R K).comp (algebraMap k R))) = σ ∧
      ∀ (a : U.At 0), (∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1) →
      ∀ (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
        (s : LivePlan (admissible d Bt.selection) Ed)
        (ts : Finset Ed.1.A), (∀ h ∈ ts, h ≠ 0) →
    let q := Ordinary.requests.{0, 0} s.plan s.allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (B : Centre U (2 * p) K L),
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ S : SeedSpread B σ, letI : TopologicalSpace B.Fibre := ⊥;
        ∃ (A : S.Actual) (occ : S.Λ ≃ Σ c, (q c).Slot),
          let req := fun x => (q (occ x).1).ask (occ x).2
          ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
            (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
            (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j) (req x).Y.V
              (carr x).left (carr x).right)
            (m : B.Fibre → (Ed.1 : Hall).Mark),
            Function.Injective δ ∧ B.M.e.comp δ = (algebraMap K₁ L).comp δ₀ ∧
            (∀ h ∈ ts, IsUnit (δ h)) ∧
            S.Marked A req carr mk diag ∧ S.Central req carr δ ∧
            S.DeskMarked req carr δ m := by
  obtain ⟨Kd, D, alg, Nd, Bt, plans⟩ := ordinary_prefix a₀ he
  refine ⟨Kd, D, alg, Nd, Bt, plans.mono ?_⟩
  intro Ed live
  exact ⟨live, ordinary_seed_at_desk (Ed := Ed) (Bt := Bt) alg he⟩

end

end SectionConjecture.LogBound.TorusSelection.Coverage
