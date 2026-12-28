import SectionConjecture.LogBound.SeedEstimates.ArcLevelData
import SectionConjecture.LogBound.SeedEstimates.BranchVelocity
import SectionConjecture.LogBound.TorusExpansion.ArcDeskExpansion
import SectionConjecture.LogBound.SeedEstimates.ArcConnectionForms
import SectionConjecture.LogBound.AbelianPanel.ArcSpreadIncrement

/-!
# The marked arc in the actual level field and panel basis

The ambient field of the scalar chart need not embed in the level field.
Compare their first jets in the given complex embeddings. The descended
Lie basis lifts to the frame of the formal tape.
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
    {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [Algebra k K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}

variable {h d R : ℕ} {K₁ : IntermediateField ℚ ℂ} {B : Desk K₁} {r : ℕ} {e : b.J ⊕ Fin n ≃ Fin r}
    {D : Module.Basis (Fin r) k W.E.total.ratLie} {lie : Fin r ↪ σ ⊕ Fin n}
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    {V : Type} {slots : (Fin h ⊕ Fin h) ↪ V}
    (dim : h = n + (Vertical.model G).dim) (E : Fin r ≃ Fin h)
    {S : FlagData K₁ h} {t : FrameData S d R}
    (level_y : ∀ i, (S.y i).val = algebraMap K ℂ
      (((U.flagData hh hinj (D.reindex (E.trans (finCongr dim)))).inArity dim).y i))
    (level_log : ∀ i j, (S.dlog (S.δ i) j).val = algebraMap K ℂ
      (((U.flagData hh hinj (D.reindex (E.trans (finCongr dim)))).inArity dim).dlog
        (((U.flagData hh hinj (D.reindex (E.trans (finCongr dim)))).inArity dim).δ i) j))
    (c : JetChart t B) (P : Primitive s e)
    (hlie : ∀ i, lie i = Sum.map b.index id (e.symm i)) (hD : CompatibleFrame s e D)
    (F : (Localization.Away U.h) →ₐ[k] MvPowerSeries (Fin h) k)
    (hF : ∀ i, F ((U.atCentre a).y (finCongr dim i)).val =
      C ((U.atCentre a).centre ((U.atCentre a).y (finCongr dim i)).val) + MvPowerSeries.X i)
    {p : Fin r → MvPowerSeries (Fin h) k}
    (hp : Presents s e p (W.family.map F
      ((U.atCentre a).fullPoint - W.family.map (Algebra.ofId k _) T)))
    (ι : B.A →+* A)
    (overlap : ∀ x y, algebraMap K ℂ (U.toField hh hinj x) = (B.val y).val →
      algebraMap (Localization.Away U.h) A x = ι y)
    (ψ : k →+* ℂ)

include level_y level_log hlie hD hF hp overlap

set_option maxHeartbeats 400000 in
theorem tape_level_entries :
    let ρ := (MvPowerSeries.map ψ).comp F.toRingHom
    (∀ i, ∃ z : Localization.Away U.h, ι (c.entry (.inl i)) =
        algebraMap (Localization.Away U.h) A z ∧
       ρ z = C (ψ ((U.atCentre a).centre ((U.atCentre a).y (finCongr dim i)).val)) + MvPowerSeries.X i) ∧
    ∀ j i, ∃ z : Localization.Away U.h, ι (c.logEntry i j) =
        algebraMap (Localization.Away U.h) A z ∧
      pderiv i (MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm j)))) = ρ z := by
  subst h
  intro ρ
  constructor
  · intro i
    let z := ((U.atCentre a).y i).val
    have coord : algebraMap K ℂ (U.toField hh hinj z) = (B.val (c.entry (.inl i))).val := by
      dsimp only [z]
      rw [U.atCentre_unit, U.toField_algebraMap, c.value]
      exact (level_y i).symm
    refine ⟨z, (overlap _ _ coord).symm, ?_⟩
    change MvPowerSeries.map ψ (F (((U.atCentre a).y i).val)) = _
    have hi := congrArg (MvPowerSeries.map ψ) (hF i)
    rw [map_add, map_C, map_X] at hi
    exact hi
  · intro j i
    have hz : (algebraMap k (Localization.Away U.h)).FormalChart
        (fun l => ((U.atCentre a).y l).val) := (U.atCentre_etale a).toAlgebra.formallyEtale
    let z := hz.basis.repr (AGp.invariant (D.coord (E.symm j)) (U.atCentre a).fullPoint) i
    have hx : algebraMap K ℂ (U.toField hh hinj z) = (B.val (c.logEntry i j)).val := by
      rw [c.logEntry_value]
      have hcoord : (D.reindex E).coord j = D.coord (E.symm j) := by
        apply LinearMap.ext
        intro v
        rw [Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.repr_reindex_apply]
      have g := U.invariant_generic a hh hinj (D.reindex E) hz i j
      rw [hcoord] at g
      exact (congrArg (algebraMap K ℂ) g).trans (level_log i j).symm
    refine ⟨z, (overlap _ _ hx).symm, ?_⟩
    rw [pderiv_map, chartLog_coord P (U.atCentre a) hlie hD hz F hF hp i (E.symm j)] <;> rfl

variable (δ : V → PowerSeries ℂ)
    {rad : Fin h → ℝ}
    (hc : ∀ l, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l)))))
    (hu : ∀ x, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (F x)))

attribute [local instance] atCentreAlgebra

include hc hu

set_option maxHeartbeats 400000 in
theorem marked_tape_level (M : (U.atCentre a).Pullback s)
    (hz : ∀ x, constantCoeff (F x) = (U.atCentre a).centre x)
    {H : Hall} {Y : AGp (Sp H.E)} {E₀ : Y.VecExt}
    {Z : E₀.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E₀.total.Lie (AbelianPanel.base H))}
    {basis : Module.Basis (Fin h) ℚ ((single Y.alg).HB (AbelianPanel.base H) ℚ 1)}
    (std : AbelianPanel.Standard E₀ Z basis L)
    (hL : ∀ m, E₀.total.exp (AbelianPanel.base H) (L m) = AbelianPanel.atMark E₀.total Z m)
    (r₀ : Pass B H)
    (row : ∀ Δ, (std.F.P.pull r₀).matrix B.val Δ = boundaryConnection (S.dlog Δ))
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
    (∀ j, (extendBasis (AbelianPanel.base H) std.b).equivFun
      (L (r₀.lift (leg 1)) - L (r₀.lift (leg 0))) j = b₀.point (slots (.inr j)) - 1) ∧
    ∃ η : B.A →+* MvPowerSeries (Fin h) ℂ, constantCoeff.comp η = B.eval (leg 1) ∧
      (∀ i, η (c.entry (.inl i)) = C (b₀.point (slots (.inl i))) + MvPowerSeries.X i) ∧
      ∀ i j, jetPartial i (b₀.restored j) = η (c.logEntry i j) := by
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
  obtain ⟨coords, deriv⟩ := tape_level_entries a dim E level_y level_log c P
    hlie hD F hF hp ι overlap ψ
  have conn (Δ : _root_.Derivation ℚ K₁ K₁) :
      std.F.P.matrix (B.val.comp r₀.ψ) Δ = boundaryConnection (S.dlog Δ) :=
    (Panel.pull_matrix std.F.sound r₀ B.val Δ).symm.trans (row Δ)
  refine ⟨?_, b₀.spread_restored ((MvPowerSeries.map ψ).comp F.toRingHom) hu _
    hc ι (fun i => c.entry (.inl i)) (fun i j => c.logEntry i j)
    (fun i => ψ ((U.atCentre a).centre (z i))) coords deriv ((q 1).comp (M.fromSpread A))
    (B.eval (leg 1)) (marks 1) δ t₀ sample hpnt (y 1) (hy 1) y₁ point (scalar 1)⟩
  intro j
  have zero : constantCoeff (MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm j)))) = 0 := by
    rw [constantCoeff_map, chartLog_selected P hlie, InverseChart.closed_point hp.centered,
      P.log.1, map_zero]
  have coord (i : Fin h) : ∃ z : Localization.Away U.h, ι (c.entry (.inl i)) =
      algebraMap (Localization.Away U.h) A z ∧ ∃ v, MvPowerSeries.map ψ (F z) = C v + MvPowerSeries.X i := by
    obtain ⟨w, hw, he⟩ := coords i
    exact ⟨w, hw, _, he⟩
  have inc := std.arc_increment_of_spread hL r₀ (fun i => c.entry (.inl i))
    (fun i => c.logEntry i j) j (c.logEntry_forms r₀ std.F.P conn j)
    ((MvPowerSeries.map ψ).comp F.toRingHom) hu _ (hc j) zero ι coord (deriv j)
    leg y cy hy (fun t => (q t).comp (M.fromSpread A)) (fun a => cq _) marks scalar 0 y₀ 1
  rw [inc, ← ((hc j).analytic.analyticAt (hy 1)).constantCoeff_seriesAt, y₁,
    ← b₀.restored_series δ _ t₀ sample hpnt j, b₀.restored_zero]

end SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
end SectionConjecture.LogBound
