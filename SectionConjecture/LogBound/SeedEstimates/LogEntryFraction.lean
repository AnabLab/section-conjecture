import SectionConjecture.LogBound.TorusExpansion.InvariantGeneric
import SectionConjecture.LogBound.SeedEstimates.LogPrimitive

/-!
# Regular fractions for the marked jet logarithm

Two evaluations agree on the overlap of the chart ring and the desk
in the generic field. The regular fraction in the marked velocity
criterion can then be taken with denominator one.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV Vertical InverseChart FormalExtension MvPowerSeries
open TorusCharts PeriodFlags TorusExpansion
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {k σ : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {O : OriginChart G} {n : ℕ} {W : Vertical.Universal G n}
    {s : W.family.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}
    {U : ScalarOpen W.family} {T : W.family.B k} (a : U.At T)
    {K : IntermediateField ℚ ℂ} [Algebra k K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}

variable {e : b.J ⊕ Fin n ≃ (Fin (n + (Vertical.model G).dim))} {D : Module.Basis (Fin (n + (Vertical.model G).dim)) k W.E.total.ratLie}
    {lie : (Fin (n + (Vertical.model G).dim)) ↪ σ ⊕ Fin n} {d R : ℕ} {t : FrameData (U.flagData hh hinj D) d R}
    {B : Desk K} (c : JetChart t B)

set_option maxHeartbeats 400000 in
theorem logEntry_fraction (P : Primitive s e)
    (hlie : ∀ i, lie i = Sum.map b.index id (e.symm i)) (hD : CompatibleFrame s e D)
    (F : (Localization.Away U.h) →ₐ[k] MvPowerSeries (Fin (n + (Vertical.model G).dim)) k)
    (hF : ∀ i, F ((U.atCentre a).y i).val =
      C ((U.atCentre a).centre ((U.atCentre a).y i).val) + X i)
    {p : (Fin (n + (Vertical.model G).dim)) → MvPowerSeries (Fin (n + (Vertical.model G).dim)) k}
    (hp : Presents s e p (W.family.map F
      ((U.atCentre a).fullPoint - W.family.map (Algebra.ofId k _) T)))
    (ρ : (Localization.Away U.h) →+* MvPowerSeries (Fin (n + (Vertical.model G).dim)) ℂ) (ρB : B.A →+* MvPowerSeries (Fin (n + (Vertical.model G).dim)) ℂ)
    (agree : ∀ x y, U.toField hh hinj x = B.val y → ρ x = ρB y)
    (j l : (Fin (n + (Vertical.model G).dim))) :
    ∃ q : InverseChart.Regular (U.atCentre a).centre,
      F q.den * pderiv j (P.chartLog u p (lie l)) = F q.num ∧
      ρ q.den * ρB (c.logEntry j l) = ρ q.num := by
  have hz : (algebraMap k (Localization.Away U.h)).FormalChart (fun i => ((U.atCentre a).y i).val) :=
    (U.atCentre_etale a).toAlgebra.formallyEtale
  let x := hz.basis.repr (AGp.invariant (D.coord l) (U.atCentre a).fullPoint) j
  have hx : U.toField hh hinj x = B.val (c.logEntry j l) := by
    rw [c.logEntry_value]
    exact U.invariant_generic a hh hinj D hz j l
  refine ⟨⟨x, 1, by simp⟩, ?_, ?_⟩
  · change F 1 * _ = F x
    rw [map_one, one_mul]
    exact chartLog_coord P (U.atCentre a) hlie hD hz F hF hp j l
  · change ρ 1 * _ = ρ x
    rw [map_one, one_mul]
    exact (agree _ _ hx).symm

set_option maxHeartbeats 400000 in
/-- The arc source records the Lie dimension as a separate natural number.
Reindex its Lie basis, leaving the scalar coordinates in their native order. -/
theorem logEntry_fraction_reindex {r : ℕ} {e' : b.J ⊕ Fin n ≃ Fin r}
    {D' : Module.Basis (Fin r) k W.E.total.ratLie} {lie' : Fin r ↪ σ ⊕ Fin n}
    (E : Fin r ≃ (Fin (n + (Vertical.model G).dim))) {t' : FrameData (U.flagData hh hinj (D'.reindex E)) d R}
    (c' : JetChart t' B) (P : Primitive s e')
    (hlie : ∀ i, lie' i = Sum.map b.index id (e'.symm i)) (hD : CompatibleFrame s e' D')
    (F : (Localization.Away U.h) →ₐ[k] MvPowerSeries (Fin (n + (Vertical.model G).dim)) k)
    (hF : ∀ i, F ((U.atCentre a).y i).val =
      C ((U.atCentre a).centre ((U.atCentre a).y i).val) + X i)
    {p : Fin r → MvPowerSeries (Fin (n + (Vertical.model G).dim)) k}
    (hp : Presents s e' p (W.family.map F
      ((U.atCentre a).fullPoint - W.family.map (Algebra.ofId k _) T)))
    (ρ : (Localization.Away U.h) →+* MvPowerSeries (Fin (n + (Vertical.model G).dim)) ℂ) (ρB : B.A →+* MvPowerSeries (Fin (n + (Vertical.model G).dim)) ℂ)
    (agree : ∀ x y, U.toField hh hinj x = B.val y → ρ x = ρB y)
    (j l : (Fin (n + (Vertical.model G).dim))) :
    ∃ q : InverseChart.Regular (U.atCentre a).centre,
      F q.den * pderiv j (P.chartLog u p (lie' (E.symm l))) = F q.num ∧
      ρ q.den * ρB (c'.logEntry j l) = ρ q.num := by
  have hz : (algebraMap k (Localization.Away U.h)).FormalChart (fun i => ((U.atCentre a).y i).val) :=
    (U.atCentre_etale a).toAlgebra.formallyEtale
  let x := hz.basis.repr (AGp.invariant (D'.coord (E.symm l)) (U.atCentre a).fullPoint) j
  have hx : U.toField hh hinj x = B.val (c'.logEntry j l) := by
    rw [c'.logEntry_value]
    have hcoord : (D'.reindex E).coord l = D'.coord (E.symm l) := by
      apply LinearMap.ext
      intro v
      rw [Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_reindex_apply]
    have g := U.invariant_generic a hh hinj (D'.reindex E) hz j l
    rw [hcoord] at g
    exact g
  refine ⟨⟨x, 1, by simp⟩, ?_, ?_⟩
  · change F 1 * _ = F x
    rw [map_one, one_mul]
    exact chartLog_coord P (U.atCentre a) hlie hD hz F hF hp j (E.symm l)
  · change ρ 1 * _ = ρ x
    rw [map_one, one_mul]
    exact (agree _ _ hx).symm

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
