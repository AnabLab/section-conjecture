import SectionConjecture.LogBound.PeriodFlags.ChartFlag
import OAI.NumberTheory.Transcendence.MixedTate.AV.XClosed
import OAI.NumberTheory.Transcendence.Geo.Log.Contract
import Mathlib.RingTheory.Derivation.Lie

/-!
# Mixed derivatives of the logarithm on the scalar chart

The coordinate derivations commute because their commutator vanishes
on the chart coordinates. The invariant forms defining the logarithmic
derivative are closed, so their values have symmetric mixed derivatives.
-/

set_option autoImplicit false
noncomputable section

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound

namespace PeriodFlags

variable {E : Type} [Field E] [CharZero E] {h : ℕ}

/-- The commutator is determined by its values on the coordinates. -/
theorem FlagData.δ_commute (S : FlagData E h) (i j : Fin h) (x : E) :
    S.δ i (S.δ j x) = S.δ j (S.δ i x) := by
  have hbr : ⁅S.δ i, S.δ j⁆ = 0 := by
    rw [S.span ⁅S.δ i, S.δ j⁆]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Derivation.commutator_apply, S.δ_y, S.δ_y]
    split_ifs <;> simp
  simpa only [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero]
    using Derivation.congr_fun hbr x

/-- Evaluate a closed one-form on two commuting vector fields. -/
private theorem closed_pairing {A : Type} [CommRing A] {P : Prelog A} (T : Diff P)
    (v w : T.Omega →ₗ[A] A) (hvw : T.BracketZero v w) (ω : T.Omega)
    (hω : T.cdga.d (T.ι ω) = 0) :
    v (T.dx (w ω)) = w (T.dx (v ω)) := by
  have e := T.lieD_contract v w hvw (T.ι ω)
  rw [Diff.contract_ι, Diff.lieD_of, Diff.lieD_apply, hω, map_zero, zero_add,
    Diff.contract_ι, Diff.d_of, Diff.contract_Dx] at e
  simpa only [Diff.baseCoeff_of] using congrArg T.baseCoeff e

variable {k : Type} [Field k] [Algebra k E]

omit [CharZero E] in
/-- Ordinary relative derivations act on the differential forms used in
the geometric closedness theorem by the usual Kähler pairing. -/
private theorem vector_exists (δ : Derivation k E E)
    (rel : AGp.Invariant.Relative k (Diff.over (Prelog.triv E) (algebraMap k E))) :
    let T := Diff.over (Prelog.triv E) (algebraMap k E)
    ∃ v : T.Omega →ₗ[E] E, (∀ x, v (T.dx x) = δ x) ∧
      ∀ ω, v (rel.kaehler ω) = δ.liftKaehlerDifferential ω := by
  let T := Diff.over (Prelog.triv E) (algebraMap k E)
  have ho : T.IsOrd (RingHom.id E) δ :=
    { add := map_add δ
      mul := δ.leibniz
      const := by rintro _ ⟨x, rfl⟩; exact δ.map_algebraMap x
      chain := False.elim }
  let v : T.Omega →ₗ[E] E := ho.triv.lift
  have hv (x : E) : v (T.dx x) = δ x := ho.triv.lift_dx x
  refine ⟨v, hv, ?_⟩
  have e : v.comp rel.kaehler = δ.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    change v (rel.kaehler (KaehlerDifferential.D k E x)) =
      δ.liftKaehlerDifferential (KaehlerDifferential.D k E x)
    rw [AGp.Invariant.Relative.kaehler_D, hv, Derivation.liftKaehlerDifferential_comp_D]
  exact fun ω => LinearMap.congr_fun e ω

set_option maxHeartbeats 400000 in
/-- Pullbacks of invariant forms have symmetric derivatives in commuting
directions, over an arbitrary field of definition. -/
theorem invariant_deriv_commute {G : AGp (Sp k)} (ℓ : Module.Dual k G.ratLie)
    (p : G.pt (Sp.pt (algebraMap k E))) (D F : Derivation k E E)
    (comm : ∀ x, D (F x) = F (D x)) :
    D (F.liftKaehlerDifferential (AGp.invariant ℓ p)) =
      F (D.liftKaehlerDifferential (AGp.invariant ℓ p)) := by
  let T := Diff.over (Prelog.triv E) (algebraMap k E)
  have rel : AGp.Invariant.Relative k T := fun x => T.dx_const ⟨x, rfl⟩
  obtain ⟨v, hv, pv⟩ := vector_exists D rel
  obtain ⟨w, hw, pw⟩ := vector_exists F rel
  have hbr : T.BracketZero v w := by
    refine .of_dx (fun _ => isUnit_one) (fun x => ?_)
    exact (hv _).trans ((congrArg D (hw x)).trans
      ((comm x).trans ((congrArg F (hv x)).symm.trans (hw _).symm)))
  have closed : T.cdga.d (T.ι (rel.kaehler (AGp.invariant ℓ p))) = 0 :=
    AGp.Invariant.Relative.closed (isUnit_iff_ne_zero.mpr two_ne_zero) rel ℓ p
  have e := closed_pairing T v w hbr _ closed
  rw [hv, hw, pw, pv] at e
  exact e

end PeriodFlags

namespace TorusCharts.ScalarOpen

open AV Vertical PeriodFlags

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  {G : AbVar k} {n : ℕ} {V : Universal G n} (U : ScalarOpen V.family)
  {E : Type} [Field E] [CharZero E] [Algebra k E]
  [Algebra (MvPolynomial (Fin n) U.C.R) E]
  [IsScalarTower k (MvPolynomial (Fin n) U.C.R) E]
  [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) E]

set_option maxHeartbeats 400000 in
/-- The logarithmic derivative of the generic point on the scalar open is closed. -/
theorem flagData_dlog_closed (hh : U.h ≠ 0)
    (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) E))
    (b : Module.Basis (Fin (n + (model G).dim)) k V.E.total.ratLie) :
    let S := U.flagData hh hinj b
    ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l) := by
  let S := U.flagData hh hinj b
  change ∀ i j l, S.δ i (U.dlog E b (S.δ j) l) = S.δ j (U.dlog E b (S.δ i) l)
  intro i j l
  rw [dlog_apply, dlog_apply]
  exact invariant_deriv_commute (G := V.E.total) (b.coord l) (U.generic E)
    (overBase k (S.δ i)) (overBase k (S.δ j)) (S.δ_commute i j)

end TorusCharts.ScalarOpen

end SectionConjecture.LogBound
