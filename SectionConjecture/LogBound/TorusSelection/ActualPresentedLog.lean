import SectionConjecture.LogBound.TorusSelection.GatePrefix
import SectionConjecture.LogBound.TorusExpansion.PresentedLog
import SectionConjecture.LogBound.TorusExpansion.RegularComplexRadius
import SectionConjecture.LogBound.TorusExpansion.RegularChartRadius

/-!
# A single scalar expansion for the actual tape and the returned branch

Use the same inverse chart, Lie slots and primitive in the sampled
logarithm and the full transverse derivative. The radius is independent
of the coding field, the interpolation and the complex embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSelection

open SAV AV Vertical TorusCharts GenericData TorusExpansion
open OAI.NumberTheory.Transcendence OAI.NumberTheory.RankCircuits.EC
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open MvPowerSeries

attribute [local instance] Counterexample.Coordinates.completedAlgebra

private theorem reindex_etale {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {h n : ℕ} (dim : h = n) (y : Fin n → A)
    (het : (MvPolynomial.eval₂Hom (algebraMap K A) y).Etale) :
    (MvPolynomial.eval₂Hom (algebraMap K A) (fun i => y (finCongr dim i))).Etale := by
  subst n
  exact het

private theorem finite_at_coordinates {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {h : ℕ} {y : Fin h → A}
    (het : (MvPolynomial.eval₂Hom (algebraMap K A) y).Etale) :
    Algebra.FiniteType K A := by
  letI : Algebra (MvPolynomial (Fin h) K) A :=
    (MvPolynomial.eval₂Hom (algebraMap K A) y).toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin h) K) A := RingHom.etale_algebraMap.mp het
  haveI : IsScalarTower K (MvPolynomial (Fin h) K) A :=
    .of_algebraMap_eq fun a => (MvPolynomial.eval₂Hom_C (algebraMap K A) y a).symm
  exact Algebra.FiniteType.trans (S := MvPolynomial (Fin h) K) inferInstance inferInstance

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L'] {B : Centre U N K L'}
  {J I H : Type} {D : B.Paths J I H} {σ : k →+* ℂ} {ι : Type} {z : ι → l.T.R}
  [Finite ι]

set_option maxHeartbeats 400000 in
theorem actual_presented_log (r : D.OnCover l.sectionAtZero z σ) (S : ArcSource l z)
    (lie : Fin (2 * f.π.a) ↪ ι ⊕ Fin f.π.a) :
    ∃ (F : Localization.Away B.chart.h →ₐ[k] MvPowerSeries (Fin (2 * f.π.a)) k)
      (w : Fin S.r → MvPowerSeries (Fin (2 * f.π.a)) k),
      FormalExtension.Presents l.sectionAtZero S.order w
        (l.φ.W.family.map F (B.chart.fullPoint - l.φ.W.family.map (Algebra.ofId k _) B.T)) ∧
      (∀ a, constantCoeff (F a) = B.chart.centre a) ∧
      (∀ j, F (B.chart.y (chartIndex j)).val =
        C (B.chart.centre (B.chart.y (chartIndex j)).val) + MvPowerSeries.X j) ∧
      S.LogOn (actualValues r) z (Function.Embedding.refl _) lie
        (fun j => S.primitive.chartLog z w (lie j)) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ ψ : k →+* ℂ,
        (∀ j, (World.inf (RingEquiv.refl ℂ)).Converges (fun _ => ε)
          (MvPowerSeries.map ψ (S.primitive.chartLog z w (lie j)))) ∧
        ∀ a, (World.inf (RingEquiv.refl ℂ)).Converges (fun _ => ε)
          (MvPowerSeries.map ψ (F a)) := by
  have radius : TorusCharts.RegularRadius := TorusCharts.regular_complex_radius
  let dim := (chart_arity f.π.toProjector).symm
  have het := reindex_etale dim (fun i => (B.chart.y i).val) B.chart_etale
  obtain ⟨F, w, hp, hχ, hF, ε, hε, hl, hc⟩ := S.presented_convergent_log radius
    r.P r.presentation z (finCongr dim).toEmbedding lie het
  haveI : Algebra.FiniteType k (Localization.Away B.chart.h) := finite_at_coordinates het
  obtain ⟨η, hη, hu⟩ := TorusCharts.RegularRadius.chart radius het hχ hF
  refine ⟨F, w, hp, hχ, hF, hl.reindex, min ε η, lt_min hε hη, fun ψ => ?_⟩
  exact ⟨fun j => (hc ψ j).restrict (fun _ => min_le_left ..),
    fun a => (hu ψ a).restrict (fun _ => min_le_right ..)⟩

end SectionConjecture.LogBound.TorusSelection
