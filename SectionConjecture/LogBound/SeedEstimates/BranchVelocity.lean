import SectionConjecture.LogBound.SeedEstimates.ReturnedArity
import SectionConjecture.LogBound.SeedEstimates.BranchResidue
import SectionConjecture.LogBound.SeedEstimates.LivePlan
import SectionConjecture.LogBound.TorusCharts.ActualValues

/-!
# The restored derivative directly from the selected branch

The inputs about the marked return are the branch of the issued table
and the torus readout of its base path. No comparison of independent
lifts, marks or embeddings is required.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound
namespace SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open SAV AV Vertical InverseChart FormalExtension MvPowerSeries
open TorusCharts PeriodFlags TorusExpansion TorusExpansion.ComplexGraph
open TorusSamples JointPlan.Centres
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.RankCircuits.EC

variable {k σ : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {O : OriginChart G} {n : ℕ} {W : Vertical.Universal G n}
    {s : W.family.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}
    {U : ScalarOpen W.family} {T : W.family.B k} (a : U.At T)
    {K : IntermediateField ℚ ℂ} [Algebra k K] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}

variable [Tangent.Current] {Pd : Desk K → Prop} {Dd : Subtype Pd} {ok : Inputs Pd}

variable {h d R : ℕ} {r : ℕ} {e : b.J ⊕ Fin n ≃ Fin r}
    {D : Module.Basis (Fin r) k W.E.total.ratLie} {lie : Fin r ↪ σ ⊕ Fin n}
    {A : Type} [CommRing A] [iA : Algebra (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    {V : Type} {slots : (Fin h ⊕ Fin h) ↪ V}
    (dim : h = n + (Vertical.model G).dim) (E : Fin r ≃ Fin h)
    {t : FrameData ((U.flagData hh hinj (D.reindex (E.trans (finCongr dim)))).inArity dim) d R}
    (c : JetChart t Dd.1) (P : Primitive s e)
    (hlie : ∀ i, lie i = Sum.map b.index id (e.symm i)) (hD : CompatibleFrame s e D)
    (F : (Localization.Away U.h) →ₐ[k] MvPowerSeries (Fin h) k)
    (hF : ∀ i, F ((U.atCentre a).y (finCongr dim i)).val =
      C ((U.atCentre a).centre ((U.atCentre a).y (finCongr dim i)).val) + X i)
    {p : Fin r → MvPowerSeries (Fin h) k}
    (hp : Presents s e p (W.family.map F
      ((U.atCentre a).fullPoint - W.family.map (Algebra.ofId k _) T)))
    (ι : Dd.1.A →+* A)
    (overlap : ∀ x y, U.toField hh hinj x = Dd.1.val y → algebraMap (Localization.Away U.h) A x = ι y)
    (ψ : k →+* ℂ) (δ : V → PowerSeries ℂ)
    {rad : Fin h → ℝ}
    (hc : ∀ l, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l)))))
    (hu : ∀ x, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (F x)))

/-- The pointed chart uses the same localization as its scalar open. -/
abbrev atCentreAlgebra : Algebra (Localization.Away (U.atCentre a).h) A := iA

attribute [local instance] atCentreAlgebra

include hlie hD hF hp overlap hc hu

variable (M : (U.atCentre a).Pullback s)

variable [Module.Free (Localization.Away M.d) (M.Cover A)] [Module.Finite (Localization.Away M.d) (M.Cover A)] [Algebra.Etale (Localization.Away M.d) (M.Cover A)]
    {N : Type} [Finite N]

set_option maxHeartbeats 400000 in
theorem branch_velocity (hz : ∀ x, constantCoeff (F x) = (U.atCentre a).centre x)
    (live : LivePlan ok Dd) (π : MvPolynomial N ℚ →+* Dd.1.A) (onto : Function.Surjective π)
    (L : LiftPairing (S := (Localization.Away M.d)) (M.Cover A) k) (i : ℕ) (x : L.Γ i)
    (origin : L.arc i = M.zeroPoint) {β : unitInterval → (Localization.Away M.d) →+* ℂ}
    (v : EmbeddingReturn Dd.1)
    (br : (live.table π onto).Branch (RingHom.id (M.Cover A)) ((M.fromSpread A).comp ι)
      (L.arcAt i ψ x).toRingHom β v)
    (b₀ : Reserved.Sample slots) (t₀ : Unit → ℂ)
    (sample : b₀.log = shiftedLog δ slots
      (fun l => MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l)))) t₀)
    (small : ∀ t, (fun j => β t ((M.values.reindex (finCongr dim)).coord j).val -
      ψ ((M.values.reindex (finCongr dim)).atOrigin j)) ∈
      (World.inf (RingEquiv.refl ℂ)).disc rad)
    (last : ∀ j, β 1 ((M.values.reindex (finCongr dim)).coord j).val = b₀.point (slots (.inl j)))
    (point : ∀ j, b₀.point (slots (.inl j)) = ψ ((M.values.reindex (finCongr dim)).atOrigin j) +
      TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl j))) :
    ∃ η : Dd.1.A →+* MvPowerSeries (Fin h) ℂ, constantCoeff.comp η = Dd.1.eval v.y ∧
      (∀ j, η (c.entry (.inl j)) = C (b₀.point (slots (.inl j))) + X j) ∧
      (∀ j l, jetPartial j (b₀.restored l) = η (c.logEntry j l)) ∧
      ArcVelocity slots b₀.delta (fun j l => η (c.logEntry j l)) := by
  let z₀ := fun i => ((U.atCentre a).y (finCongr dim i)).val
  have center (j : Fin h) : (M.values.reindex (finCongr dim)).atOrigin j =
      (U.atCentre a).centre (z₀ j) := M.atOrigin (finCongr dim j)
  simp only [center] at small point
  have het : (MvPolynomial.eval₂Hom (algebraMap k (Localization.Away U.h)) z₀).Etale := by
    subst h
    exact U.atCentre_etale a
  obtain ⟨desk, hx, scalar⟩ := M.branch_residue z₀ het F hz hF ψ hu ι L i x origin br small
    (fun j => TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl j))) (fun j => (last j).trans (point j))
  obtain ⟨entry, η, res, chart, deriv, speed⟩ :=
    returned_velocity_at_arity a dim E c P hlie hD F hF hp ι overlap ψ δ hc hu
      ((br.path 1).comp (M.fromSpread A)) (Dd.1.eval v.y) desk b₀ t₀ sample hx scalar
  refine ⟨η, res, fun j => ?_, fun j l => ?_, speed⟩
  · rw [chart, entry, point]
  · rw [b₀.restored_partial, deriv]

end SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
end SectionConjecture.LogBound
