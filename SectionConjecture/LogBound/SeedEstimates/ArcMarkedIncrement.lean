import SectionConjecture.LogBound.SeedEstimates.BranchVelocity
import SectionConjecture.LogBound.InverseChart.Order
import SectionConjecture.LogBound.SeedEstimates.ArcConnectionForms
import SectionConjecture.LogBound.AbelianPanel.ArcSpreadIncrement

/-!
# The full Lie increment at the marked arc endpoint

The leg starts over T. Its logarithm is normalized by subtracting
the value on that same lift at the initial point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound
namespace SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV Vertical InverseChart FormalExtension MvPowerSeries
open TorusCharts PeriodFlags TorusExpansion TorusExpansion.ComplexGraph
open TorusSamples JointPlan.Centres
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.RankCircuits.EC
open AlgebraicGeometry GeometricFamilies
open AGp (extendBasis)
open Cell (single)

variable {k σ : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {O : OriginChart G} {n : ℕ} {W : Vertical.Universal G n}
    {s : W.family.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}
    {U : ScalarOpen W.family} {T : W.family.B k} (a : U.At T)
    {K : IntermediateField ℚ ℂ} [Algebra k K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}

variable {h d R : ℕ} {B : Desk K} {r : ℕ} {e : b.J ⊕ Fin n ≃ Fin r}
    {D : Module.Basis (Fin r) k W.E.total.ratLie} {lie : Fin r ↪ σ ⊕ Fin n}
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    {V : Type} {slots : (Fin h ⊕ Fin h) ↪ V}
    (dim : h = n + (Vertical.model G).dim) (E : Fin r ≃ Fin h)
    {t : FrameData ((U.flagData hh hinj (D.reindex (E.trans (finCongr dim)))).inArity dim) d R}
    (c : JetChart t B) (P : Primitive s e)
    (hlie : ∀ i, lie i = Sum.map b.index id (e.symm i)) (hD : CompatibleFrame s e D)
    (F : (Localization.Away U.h) →ₐ[k] MvPowerSeries (Fin h) k)
    (hF : ∀ i, F ((U.atCentre a).y (finCongr dim i)).val =
      C ((U.atCentre a).centre ((U.atCentre a).y (finCongr dim i)).val) + MvPowerSeries.X i)
    {p : Fin r → MvPowerSeries (Fin h) k}
    (hp : Presents s e p (W.family.map F
      ((U.atCentre a).fullPoint - W.family.map (Algebra.ofId k _) T)))
    (ι : B.A →+* A)
    (overlap : ∀ x y, U.toField hh hinj x = B.val y → algebraMap (Localization.Away U.h) A x = ι y)
    (ψ : k →+* ℂ)

include hlie hD hF hp overlap

set_option maxHeartbeats 400000 in
theorem arc_entries :
    let ρ := (MvPowerSeries.map ψ).comp F.toRingHom
    (∀ i, ∃ z : Localization.Away U.h, ι (c.entry (.inl i)) =
        algebraMap (Localization.Away U.h) A z ∧ ∃ v, ρ z = C v + MvPowerSeries.X i) ∧
    ∀ j i, ∃ z : Localization.Away U.h, ι (c.logEntry i j) =
        algebraMap (Localization.Away U.h) A z ∧
      pderiv i (MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm j)))) = ρ z := by
  subst h
  intro ρ
  constructor
  · intro i
    let z := ((U.atCentre a).y i).val
    have coord : U.toField hh hinj z = B.val (c.entry (.inl i)) := by
      dsimp only [z]
      rw [U.atCentre_unit, U.toField_algebraMap, c.value] <;> rfl
    refine ⟨z, (overlap _ _ coord).symm, ψ ((U.atCentre a).centre z), ?_⟩
    change MvPowerSeries.map ψ (F (((U.atCentre a).y i).val)) = _
    have hi := congrArg (MvPowerSeries.map ψ) (hF i)
    rw [map_add, map_C, map_X] at hi
    exact hi
  · intro j i
    have hz : (algebraMap k (Localization.Away U.h)).FormalChart
        (fun l => ((U.atCentre a).y l).val) := (U.atCentre_etale a).toAlgebra.formallyEtale
    let z := hz.basis.repr (AGp.invariant (D.coord (E.symm j)) (U.atCentre a).fullPoint) i
    have hx : U.toField hh hinj z = B.val (c.logEntry i j) := by
      rw [c.logEntry_value]
      have hcoord : (D.reindex E).coord j = D.coord (E.symm j) := by
        apply LinearMap.ext
        intro v
        rw [Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_reindex_apply]
      have g := U.invariant_generic a hh hinj (D.reindex E) hz i j
      rw [hcoord] at g
      exact g
    refine ⟨z, (overlap _ _ hx).symm, ?_⟩
    rw [pderiv_map, chartLog_coord P (U.atCentre a) hlie hD hz F hF hp i (E.symm j)] <;> rfl

variable (δ : V → PowerSeries ℂ)
    {rad : Fin h → ℝ}
    (hc : ∀ l, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l)))))
    (hu : ∀ x, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (F x)))

attribute [local instance] atCentreAlgebra

include c hc hu

set_option maxHeartbeats 400000 in
theorem marked_arc_increment (M : (U.atCentre a).Pullback s)
    (hz : ∀ x, constantCoeff (F x) = (U.atCentre a).centre x)
    {H : Hall} {Y : AGp (Sp H.E)} {E₀ : Y.VecExt}
    {Z : E₀.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E₀.total.Lie (AbelianPanel.base H))}
    {basis : Module.Basis (Fin h) ℚ ((single Y.alg).HB (AbelianPanel.base H) ℚ 1)}
    (std : AbelianPanel.Standard E₀ Z basis L)
    (hL : ∀ m, E₀.total.exp (AbelianPanel.base H) (L m) = AbelianPanel.atMark E₀.total Z m)
    (r₀ : Pass B H)
    (row : ∀ Δ, std.F.P.matrix (B.val.comp r₀.ψ) Δ = boundaryConnection
      (((U.flagData hh hinj (D.reindex (E.trans (finCongr dim)))).inArity dim).dlog Δ))
    (leg : C(unitInterval, B.Mark)) (q : unitInterval → M.Cover A →+* ℂ)
    (cq : ∀ z, Continuous fun t => q t z)
    (x₀ : Sol M.zeroPoint (M.Cover A)) (start : q 0 = ψ.comp x₀.toRingHom)
    (marks : ∀ t, B.eval (leg t) = (q t).comp ((M.fromSpread A).comp ι))
    (β : unitInterval → Localization.Away M.d →+* ℂ)
    (above : ∀ t, (q t).comp (algebraMap (Localization.Away M.d) (M.Cover A)) = β t)
    (b₀ : Reserved.Sample slots) (t₀ : Unit → ℂ)
    (sample : b₀.log = shiftedLog δ slots
      (fun l => MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l)))) t₀)
    (small : ∀ t, (fun j => β t ((M.values.reindex (finCongr dim)).coord j).val -
      ψ ((M.values.reindex (finCongr dim)).atOrigin j)) ∈
      (World.inf (RingEquiv.refl ℂ)).disc rad)
    (last : ∀ j, β 1 ((M.values.reindex (finCongr dim)).coord j).val = b₀.point (slots (.inl j)))
    (point : ∀ j, b₀.point (slots (.inl j)) = ψ ((M.values.reindex (finCongr dim)).atOrigin j) +
      TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl j)))
    (hpnt : ∀ j, b₀.point (slots (.inr j)) - 1 = TorusExpansion.ComplexGraph.value δ t₀ (slots (.inr j))) :
    ∀ j, (extendBasis (AbelianPanel.base H) std.b).equivFun
      (L (r₀.lift (leg 1)) - L (r₀.lift (leg 0))) j = b₀.point (slots (.inr j)) - 1 := by
  let z := fun i => ((U.atCentre a).y (finCongr dim i)).val
  have center (j : Fin h) : (M.values.reindex (finCongr dim)).atOrigin j =
      (U.atCentre a).centre (z j) := M.atOrigin (finCongr dim j)
  simp only [center] at small point
  have het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U.h)) z).Etale := by
    subst h
    exact U.atCentre_etale a
  let y (t : unitInterval) (i : Fin h) :=
    q t (M.fromSpread A (algebraMap (Localization.Away U.h) A (z i))) -
      ψ ((U.atCentre a).centre (z i))
  have read (t : unitInterval) (i : Fin h) :
      q t (M.fromSpread A (algebraMap (Localization.Away U.h) A (z i))) =
        β t ((M.values.reindex (finCongr dim)).coord i).val := by
    refine (congrArg (q t) (M.fromSpread_apply A (z i))).trans ?_
    exact RingHom.congr_fun (above t) _
  have hy : ∀ t, y t ∈ (World.inf (RingEquiv.refl ℂ)).disc rad := by
    intro t
    simp only [y, read]
    exact small t
  have cy : Continuous y := continuous_pi fun i => (cq _).sub continuous_const
  have y₀ : y 0 = 0 := by
    funext i
    apply sub_eq_zero.mpr
    rw [start, RingHom.comp_apply]
    exact congrArg ψ ((M.fibreEquiv A x₀).commutes (z i))
  have y₁ : y 1 = fun i => TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl i)) := by
    funext i
    simp only [y, read, last, point, add_sub_cancel_left]
  have scalar (t : unitInterval) :=
    (M.cover_residue z het F hz hF ψ hu q cq 0 x₀ start hy t (y t)
      (by intro i; dsimp only [y]; abel)).2
  obtain ⟨coords, deriv⟩ := arc_entries a dim E c P hlie hD F hF hp ι overlap ψ
  intro j
  have zero : constantCoeff (MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm j)))) = 0 := by
    rw [constantCoeff_map, chartLog_selected P hlie, InverseChart.closed_point hp.centered,
      P.log.1, map_zero]
  have inc := std.arc_increment_of_spread hL r₀ (fun i => c.entry (.inl i))
    (fun i => c.logEntry i j) j (c.logEntry_forms r₀ std.F.P row j)
    ((MvPowerSeries.map ψ).comp F.toRingHom) hu _ (hc j) zero ι coords (deriv j)
    leg y cy hy (fun t => (q t).comp (M.fromSpread A)) (fun a => cq _) marks scalar 0 y₀ 1
  rw [inc, ← ((hc j).analytic.analyticAt (hy 1)).constantCoeff_seriesAt, y₁,
    ← b₀.restored_series δ _ t₀ sample hpnt j, b₀.restored_zero]

end SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
end SectionConjecture.LogBound
