import SectionConjecture.LogBound.TorusExpansion.SpreadAgreement
import SectionConjecture.LogBound.SeedEstimates.LogPrimitive
import SectionConjecture.LogBound.TorusExpansion.RecenterChart

/-!
# Compatible expansions at a point of the marking cover

The two scalar identities on the original inverse chart determine
the constants and translated parameters in its analytic return.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

namespace TorusExpansion

open MvPowerSeries OAI.NumberTheory.RankCircuits.EC

variable {k E : Type} [Field k] [CommRing E] [Algebra k E] {h : ℕ}

/-- The residue of the full analytic inverse, including its values on
the constant field and the translated coordinates. -/
theorem sample_residue (χ : E →ₐ[k] k) (F : E →ₐ[k] MvPowerSeries (Fin h) k)
    (z : Fin h → E) (hF : ∀ i, F (z i) = C (χ (z i)) + X i)
    (ψ : k →+* ℂ) {w : World} {r : Fin h → ℝ} {y : Fin h → ℂ}
    (hy : y ∈ w.disc r) (q : E →+* ℂ)
    (hq : ∀ a, q a = w.sum (MvPowerSeries.map ψ (F a)) y) :
    (∀ a, q (algebraMap k E a) = ψ a) ∧
      ∀ i, q (z i) = ψ (χ (z i)) + y i := by
  constructor
  · intro a
    rw [hq, F.commutes, ← c_eq_algebraMap, map_C, w.sum_C]
  · intro i
    rw [hq, hF, map_add, map_C, map_X,
      (w.converges_C r _).sum_add (w.converges_X r _) hy, w.sum_C, w.sum_X]

end TorusExpansion

namespace SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV Vertical TorusCharts PeriodFlags MvPowerSeries
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {n : ℕ} {W : Vertical.Universal G n}
    {U : ScalarOpen W.family} {T : W.family.B k} (a : U.At T)
    {K : IntermediateField ℚ ℂ} [Algebra k K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}

variable {D : Module.Basis (Fin (n + (Vertical.model G).dim)) k W.E.total.ratLie}
    {d R : ℕ} {t : FrameData (U.flagData hh hinj D) d R}
    {B : Desk K} (c : JetChart t B)

set_option maxHeartbeats 400000 in
theorem at_spread_return {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    (ι : B.A →+* A) (q : A →+* ℂ)
    (overlap : ∀ x y, U.toField hh hinj x = B.val y → algebraMap (Localization.Away U.h) A x = ι y) :
    let χ := q.comp (algebraMap (Localization.Away U.h) A)
    let φ := q.comp ι
    ∃ (ρ : (Localization.Away U.h) →+* (MvPowerSeries (Fin (n + (Vertical.model G).dim)) ℂ)) (η : B.A →+* (MvPowerSeries (Fin (n + (Vertical.model G).dim)) ℂ)),
      Function.Injective ρ ∧ constantCoeff.comp ρ = χ ∧ constantCoeff.comp η = φ ∧
      (∀ b, ρ (algebraMap k (Localization.Away U.h) b) = C (χ (algebraMap k (Localization.Away U.h) b))) ∧
      (∀ i, ρ ((U.atCentre a).y i).val = C (χ ((U.atCentre a).y i).val) + X i) ∧
      (∀ i, η (c.entry (.inl i)) = C (φ (c.entry (.inl i))) + X i) ∧
      ∀ x y, U.toField hh hinj x = B.val y → ρ x = η y := by
  intro χ φ
  let z : Fin (n + (Vertical.model G).dim) → Localization.Away U.h :=
    fun i => ((U.atCentre a).y i).val
  obtain ⟨ρ, η, res, res', base, hz, h⟩ := spread_expansions (E := Localization.Away U.h) (k := k) z (U.atCentre_etale a) ι q
  have agree (x y) (e : U.toField hh hinj x = B.val y) := h x y (overlap x y e)
  have coord (i : (Fin (n + (Vertical.model G).dim))) : U.toField hh hinj (z i) = B.val (c.entry (.inl i)) := by
    dsimp only [z]
    rw [U.atCentre_unit, U.toField_algebraMap, c.value] <;> rfl
  refine ⟨ρ, η, ?_, res, res', base, hz, ?_, agree⟩
  · letI : Algebra ℚ (Localization.Away U.h) := ((algebraMap k (Localization.Away U.h)).comp (algebraMap ℚ k)).toAlgebra
    have hi := U.toField_injective_of_injective hh hinj
    have : IsDomain (Localization.Away U.h) := hi.isDomain _
    have basis : IsTranscendenceBasis ℚ (fun j => U.toField hh hinj (z j)) := by
      simp only [coord, c.value, FrameData.val]
      exact (U.flagData hh hinj D).isTranscendenceBasis
    apply ChartField.expansion_injective (U.toField hh hinj) hi z basis ρ
    simp only [hz]
    exact algebraicIndependent_shifted_coordinates (fun i => χ (z i))
  · intro i
    have eq : χ (z i) = φ (c.entry (.inl i)) := congrArg q (overlap _ _ (coord i))
    exact (agree _ _ (coord i)).symm.trans ((hz i).trans (by rw [eq]))

end SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
end SectionConjecture.LogBound
