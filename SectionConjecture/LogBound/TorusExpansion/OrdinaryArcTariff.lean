import SectionConjecture.LogBound.PointArc.Endpoint
import SectionConjecture.LogBound.PointEndpoint.SharedArcPrices
import SectionConjecture.LogBound.TorusExpansion.ArcSources
import SectionConjecture.LogBound.TorusExpansion.DigitArc

/-!
# The exact archimedean charge of the ordinary arc

The group generators have value one at the origin, and the primitive
coordinates are assembled with constant one. The digit substitution
preserves both constants, so taking the radical incurs the same charge
at every interpolation level and every complex embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open SAV AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open MvPowerSeries InverseChart FormalExtension Vertical.Family
open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open MovingGates.Radial Ground

attribute [local instance] completedAlgebra FixedField.number

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {T : Tower l.sectionAtZero u}
  {W : Patch T (PadicAlgCl p)} {z : ρ → l.T.R} {I : Finset (PadicAlgCl p)}
  {V : Values l.T τ} {B : Disk l.T ℂ_[p]} {K : IntermediateField ℚ k}
  [Finite σ] [Finite ρ] [Finite τ] {R c : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K I R}
  {hv : V.Fits B} {hw : Nested W B} {S : ArcSource l u}
  {A : OnTower Q.ground hv hw z S.b (S.a ^ 2)}
  {s : l.Multiple} {d : LocalData W z I s} {L : Type} [Field L]

set_option maxHeartbeats 400000 in
/-- The initial root on every ordinary coordinate can be taken to be one. -/
theorem ArcSource.Matches.ordinary_arc_constant (hA : S.Matches A)
    (norm : ∀ i, l.T.origin (u i) = 1) (Y : Interpolation A c d) (n : ℕ)
    (φ : Q.ground.F →+* L) (i : Slots σ ρ P.a) :
    PointArc.ordinary φ (Y.arc n) i 0 = 1 := by
  have center : A.expansion.chart.center (.inl i) = 1 := by
    obtain ⟨g, w, he, hg, hw'⟩ := hA
    change MvPowerSeries.coeff 0 (A.expansion.series (.inl i)) = 1
    rw [he, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    apply Q.ground.F.val.toRingHom.injective
    rw [map_one]
    rcases i with j | j
    · change Q.ground.F.val.toRingHom (constantCoeff (g (.inl j))) = 1
      rw [← constantCoeff_map, hg]
      change constantCoeff (scale S.b.J (S.a ^ 2 : k) (S.f (u j))) = 1
      rw [scale_constant, S.inverse.origin, norm]
    · change Q.ground.F.val.toRingHom (constantCoeff (1 + w j)) = 1
      rw [map_add, map_one, map_add, map_one, ← constantCoeff_map, hw', scale_constant,
        RegularForms.entries_zero, add_zero]
  change φ (PowerSeries.coeff 0 (Y.arc n (.inl i))) = 1
  let ψ := (IsAlgClosed.lift (R := ℚ) (S := Q.ground.F) (M := ℂ)).toRingHom
  have h : PowerSeries.constantCoeff (Y.arc n (.inl i)) = A.expansion.chart.center (.inl i) :=
    ψ.injective (arcPoint_eq ψ A.expansion Q.rule c (Y.targets n) (.inl i))
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h, center, map_one]

/-- The loss has no dependence on the order of the radical, the
coefficient field or the embedding. Only the truncation length remains. -/
theorem ArcSource.Matches.ordinary_arc_charge (hA : S.Matches A)
    (norm : ∀ i, l.T.origin (u i) = 1) (Y : Interpolation A c d) (n : ℕ)
    (φ : Q.ground.F →+* L) (ι : L →+* ℂ) (cut N : ℕ) (i : Slots σ ρ P.a) :
    PointArc.charge (PointArc.ordinary φ (Y.arc n) i) cut none ι N =
      10 + Real.log ((cut : ℝ) + 2) := by
  exact PointArc.charge_at_one _ cut ι N (hA.ordinary_arc_constant norm Y n φ i)

end SectionConjecture.LogBound.TorusExpansion
