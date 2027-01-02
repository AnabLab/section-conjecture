import SectionConjecture.LogBound.TorusSelection.GateGoals
import SectionConjecture.LogBound.TorusCharts.FixedCentre
import SectionConjecture.LogBound.SeedBridge.PrefixAssembly
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Localization.Integral

/-!
# The choices before the stages of `gate_lists`

Trperiod 387–412 and 1129–1157, trmark 95–151. Part of #2920: the last step from the stage
goals (`GateGoals`) to the target of `gate_lists`.

Before any stage, choose in this order:

* the scalar open `U` with its point `a₀` at the zero section (`scalar_open`);
* the generic field `K`, the fraction field of the coordinate ring of `U`, with an embedding
  into `ℂ` that extends one of the constants (`ScalarOpen.extend_scalars`);
* the relative algebraic closure `L` of `K` in `ℂ`, as in `prefix_desk`;
* the inputs of the marked sector over `L` with an integral marking
  (`SeedBridge.prefix_inputs_integral`).

`target_of_calibrated_rules` then applies `target_of_stage_goals`. What it still assumes is
the calibrated rules at every stage, for every such choice: the hypothesis of `stage_rules`,
with all its parameters.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Availability
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedBridge

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

attribute [local instance] Tangent.Edge.current

set_option maxHeartbeats 400000 in
/-- **The target of `gate_lists` from the calibrated rules** (Sections 12–14 and 17–23.8;
trperiod 1129–1157 and trmark 95–151 for the choices). Fix the setup `e`. Choose the scalar
open, the generic field `K` with its embedding into `ℂ`, its relative algebraic closure `L`
in `ℂ`, and the inputs of the marked sector over `L` with an integral marking. If the
calibrated rules hold at every stage for every such choice (`rules`, the hypothesis of
`stage_rules` with all its parameters: the fields, the inputs `A` with their integral marking,
the point `a₀`, the accuracy `ε` and the stage order `w`), then `Target l` holds, which is the
statement of `gate_lists`. -/
theorem target_of_calibrated_rules (e : Setup l)
    (rules : ∀ {U : ScalarOpen l.φ.W.family} {K L : Type} [Field K] [CharZero K]
      [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
      [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K ℂ]
      [Field L] [CharZero L] [Algebra k L] [Algebra L ℂ] [Algebra k ℂ] [IsScalarTower k L ℂ]
      [Algebra (MvPolynomial (Fin f.π.a) U.C.R) L]
      [IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) L]
      [Algebra.IsAlgebraic (MvPolynomial (Fin f.π.a) U.C.R) L]
      [Algebra k K] [Algebra K L] [IsScalarTower K L ℂ] [Algebra.IsAlgebraic K L]
      [IsScalarTower k K ℂ] [IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) K]
      [IsScalarTower (MvPolynomial (Fin f.π.a) U.C.R) K L]
      {hh : U.h ≠ 0}
      {hinj : Function.Injective (algebraMap (MvPolynomial (Fin f.π.a) U.C.R) L)}
      {A : SectorInputs U hh hinj} (O : MarkedOrigin A), A.A.Calibrated A.abVar →
      ∀ a₀ : U.At 0, (∀ j, evaluate a₀.χ (U.t.values 0) (U.z j) = 1) →
      ∀ {ε : ℝ}, 0 < ε → ∀ {a : StageAt e}
        {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
        (w : StageOrder (U := U) (K := K) (algebraMap k ℂ) ε O.tests O.source O.closed a n),
        w.OriginalAt → w.toPlan.RulesWith w.IssuedPrefix) :
    Target l := by
  obtain ⟨U, a₀, hd, one⟩ := scalar_open l
  let R := MvPolynomial (Fin f.π.a) U.C.R
  let : IsDomain R := hd
  let K := FractionRing R
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  -- the constants in `ℂ`, then the generic field
  let σ₀ : k →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := k) (M := ℂ)).toRingHom
  obtain ⟨τ, hτ⟩ := U.extend_scalars (E := K) σ₀
  let : Algebra K ℂ := τ.toAlgebra
  let : Algebra k ℂ := σ₀.toAlgebra
  have he : (algebraMap K ℂ).comp ((algebraMap R K).comp (algebraMap k R)) = algebraMap k ℂ := by
    rw [← IsScalarTower.algebraMap_eq k R K]
    exact RingHom.ext hτ
  have : IsScalarTower k K ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    rw [← he, IsScalarTower.algebraMap_eq k R K]
    rfl
  -- the relative algebraic closure, as in `prefix_desk`
  let F := ↥(algebraicClosure K ℂ)
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed K
  let : Algebra R F := ((algebraMap K F).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K F := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k F := ((algebraMap R F).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k F ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k ℂ x = algebraMap F ℂ (algebraMap K F (algebraMap R K (algebraMap k R x)))
    rw [← IsScalarTower.algebraMap_apply K F ℂ]
    exact (RingHom.congr_fun he x).symm
  have : Algebra.IsAlgebraic R F :=
    (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := K) (C := F)).mpr inferInstance
  have inj : Function.Injective (algebraMap R F) :=
    (algebraMap K F).injective.comp (IsFractionRing.injective R K)
  have hh : U.h ≠ 0 := fun h => a₀.regular (by rw [h, map_zero])
  have hdim : 0 < (model (Projection.Geometry.target f.π.toProjector)).dim := by
    rw [model_target_dim (f := f)]
    exact c₀.positive.trans_le f.dimension
  obtain ⟨A, integral⟩ := prefix_inputs_integral (V := l.φ.W) (K := F) a₀ hh inj hdim
  exact target_of_stage_goals (K := K) (L := F) (ε := 1) e A a₀ ⟨0, by omega⟩ one_pos
    fun O _ w original => rules O integral a₀ one one_pos w original

set_option maxHeartbeats 400000 in
/-- **Calibrated rules at one stage** (Sections 12–14 and 17–23.8, trmark 95–151
and 163–220, trchoice 348–416, trsync 100–164, addendum Statement 9 with errata
A-1 and A-3 through A-6). Large, needs further decomposition.

Use the integral marking of the given sector. Calibrate the register on the finite
family of reference windows including the original one (`original`). Fix the tours
and the menu, floor and probe before admitting prices. For the same admitted data
produce the ordinary and H banks, using `HReading.banks_for_rules` for the latter
after constructing the offers. For the trial comparison use the prefix chart and
the readings of those banks, keeping the same references through selection. -/
theorem calibrated_rules [Tangent.Current] {e : Setup l}
    {U : ScalarOpen l.φ.W.family} {K L : Type} [Field K] [CharZero K]
    [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
    [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K ℂ]
    [Field L] [CharZero L] [Algebra k L] [Algebra L ℂ] [Algebra k ℂ] [IsScalarTower k L ℂ]
    [Algebra (MvPolynomial (Fin f.π.a) U.C.R) L]
    [IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra.IsAlgebraic (MvPolynomial (Fin f.π.a) U.C.R) L]
    [Algebra k K] [Algebra K L] [IsScalarTower K L ℂ] [Algebra.IsAlgebraic K L]
    [IsScalarTower k K ℂ] [IsScalarTower k (MvPolynomial (Fin f.π.a) U.C.R) K]
    [IsScalarTower (MvPolynomial (Fin f.π.a) U.C.R) K L]
    {hh : U.h ≠ 0}
    {hinj : Function.Injective (algebraMap (MvPolynomial (Fin f.π.a) U.C.R) L)}
    {A : SectorInputs U hh hinj} (O : MarkedOrigin A) (integral : A.A.Calibrated A.abVar)
    (a₀ : U.At 0) (one : ∀ j, evaluate a₀.χ (U.t.values 0) (U.z j) = 1)
    {ε : ℝ} (hε : 0 < ε) {a : StageAt e}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (w : StageOrder (U := U) (K := K) (algebraMap k ℂ) ε O.tests O.source O.closed a n)
    (original : w.OriginalAt) :
    w.toPlan.RulesWith w.IssuedPrefix := by
  sorry

end

end SectionConjecture.LogBound.TorusSelection.Coverage
