import SectionConjecture.LogBound.SeedBridge.DeskField
import SectionConjecture.LogBound.TorusSelection.SeedProducer

/-!
# The pointed evaluation for the ordinary seed source

Trmark 153–209 and trperiod 1129–1157. Choose one finite field extension
for the refined desk, before the requests or their finite tests. The
ordinary seed construction retains the same evaluation through the
inclusion of the centre ring and uses the marks of this very spread.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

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
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

set_option maxHeartbeats 400000 in
/-- Use the algebraicity from `SeedBridge.marked_sector_tests` on the
field of the refined desk. The initial point, the constant embedding
and injectivity are independent of the live plan and its tests. -/
theorem ordinary_seed_at_desk [Algebra K ℂ]
    (alg : ∀ w : Kd, IsAlgebraic K w.val)
    (he : (algebraMap K ℂ).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R))) = σ) :
    ∃ (K₁ : IntermediateField K ℂ) (_ : FiniteDimensional K K₁) (δ₀ : Ed.1.A →+* K₁),
      Function.Injective δ₀ ∧ (algebraMap K₁ ℂ).comp δ₀ = (Ed.1 : Hall).a.toRingHom ∧
      (algebraMap K₁ ℂ).comp ((algebraMap K K₁).comp
        ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
          (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ ∧
      ∀ (a : U.At 0), (∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1) →
      ∀ (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
        (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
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
            Function.Injective δ ∧ B.M.e.comp δ = (algebraMap K₁ L).comp δ₀ ∧ (∀ h ∈ ts, IsUnit (δ h)) ∧
            S.Marked A req carr mk diag ∧ S.Central req carr δ ∧ S.DeskMarked req carr δ m := by
  obtain ⟨K₁, fd, δ₀, point, inj⟩ := SeedBridge.finite_desk_evaluation Ed.1 alg
  have constants : (algebraMap K₁ ℂ).comp ((algebraMap K K₁).comp
      ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
        (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ := by
    rw [← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq K K₁ ℂ]
    exact he
  refine ⟨K₁, fd, δ₀, inj, point, constants, ?_⟩
  intro a one i s ts hts q
  have nonzero (h) (hh : h ∈ ts) : δ₀ h ≠ 0 := by
    intro hz
    exact hts h hh (inj (hz.trans (map_zero δ₀).symm))
  obtain ⟨L, iL, iKL, iK₁L, iT, B, hB, hcard, hi, S, A, occ, carr, δ, mk, diag, m,
    eq, units, marked, central, desk⟩ :=
    ordinary_seed_source a one i s δ₀ (algebraMap K₁ ℂ) constants point ts nonzero
  refine ⟨L, iL, iKL, iK₁L, iT, B, hB, hcard, hi, S, A, occ, carr, δ, mk, diag, m,
    ?_, eq, units, marked, central, desk⟩
  intro x y h
  apply inj
  apply (algebraMap K₁ L).injective
  exact (RingHom.congr_fun eq x).symm.trans
    ((congrArg B.M.e h).trans (RingHom.congr_fun eq y))

end
end SectionConjecture.LogBound.TorusSelection.Coverage
