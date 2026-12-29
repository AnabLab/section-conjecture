import SectionConjecture.LogBound.TorusSelection.PointedSource
import SectionConjecture.LogBound.TorusCharts.ActualValues
import SectionConjecture.LogBound.SeedEstimates.PrincipalDesks
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Localization.Integral

/-!
# The principal desk for the ordinary seed source

Trperiod 1129–1157. Run the prefix assembly over the relative algebraic
closure of the generic field in the prescribed complex embedding. Keep
the desk, tests and plans and descend algebraicity to the fraction field
used by `ordinary_seed_at_desk`.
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

/-- Keeping the principal predicate explicit makes the directedness
of the refinement order available when choosing an actual desk. -/
def PrincipalPlans (F : Type) [Field F] [Algebra F ℂ] : Prop :=
  ∃ (M : IntermediateField ℚ ℂ) (D : Desk M), (∀ w : M, IsAlgebraic F w.val) ∧
    ∃ (Nd : Generators (⟨D, principal.self D⟩ : Subtype (principal D))) (Bt : Tests Nd),
      ∀ᶠ Ed : Subtype (principal D) in Filter.atTop,
        Nonempty (LivePlan (admissible (⟨D, principal.self D⟩ : Subtype (principal D))
          Bt.selection) Ed)

set_option maxHeartbeats 600000 in
omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- The assembly on algebraically closed fields gives one desk with live
plans on all sufficiently fine principal refinements, before the choice
of any requests or finite tests at the refined desk. -/
theorem prefix_desk [Algebra K ℂ]
    (a : U.At 0)
    (he : (algebraMap K ℂ).comp ((algebraMap R K).comp (algebraMap k R)) = σ)
    (assembly : ∀ {F : Type} [Field F] [CharZero F] [Algebra k F] [Algebra F ℂ]
      [Algebra k ℂ] [IsScalarTower k F ℂ] [Algebra R F] [IsScalarTower k R F]
      [Algebra.IsAlgebraic R F] [IsAlgClosed F] {T : l.φ.W.family.B k},
      U.At T → U.h ≠ 0 → Function.Injective (algebraMap R F) →
      0 < (model (Projection.Geometry.target f.π.toProjector)).dim →
      PrincipalPlans F) :
    PrincipalPlans K := by
  let F := ↥(algebraicClosure K ℂ)
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed K
  let : Algebra k ℂ := σ.toAlgebra
  let : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k F := ((algebraMap R F).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    change σ x = algebraMap F ℂ (algebraMap K F (algebraMap R K (algebraMap k R x)))
    rw [← IsScalarTower.algebraMap_apply K F ℂ]
    exact (RingHom.congr_fun he x).symm
  have : IsDomain R := Function.Injective.isDomain (algebraMap R K) (IsFractionRing.injective R K)
  have : Algebra.IsAlgebraic R F :=
    (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := K) (C := F)).mpr inferInstance
  have inj : Function.Injective (algebraMap R F) :=
    (algebraMap K F).injective.comp (IsFractionRing.injective R K)
  have hh : U.h ≠ 0 := fun h => a.regular (by rw [h, map_zero])
  have hd : 0 < (model (Projection.Geometry.target f.π.toProjector)).dim := by
    rw [model_target_dim (f := f)]
    exact c₀.positive.trans_le f.dimension
  obtain ⟨Kd, D, h, Nd, Bt, plans⟩ := assembly (F := F) a hh inj hd
  exact ⟨Kd, D, fun w => (h w).restrictScalars K, Nd, Bt, plans⟩

/-- Expose the binders in the order used by `ordinary_seed_at_desk`. -/
theorem PrincipalPlans.seed {E : Type} [Field E] [Algebra E ℂ] (h : PrincipalPlans E) :
    ∃ (Kd : IntermediateField ℚ ℂ) (Pd : Desk Kd → Prop) (d : Subtype Pd)
      (Nd : Generators d) (Bt : Tests Nd), (∀ w : Kd, IsAlgebraic E w.val) ∧
        ∀ᶠ Ed : Subtype Pd in Filter.atTop, Nonempty (LivePlan (admissible d Bt.selection) Ed) := by
  obtain ⟨Kd, D, alg, Nd, Bt, plans⟩ := h
  exact ⟨Kd, principal D, ⟨D, principal.self D⟩, Nd, Bt, alg, plans⟩

end

end SectionConjecture.LogBound.TorusSelection.Coverage
