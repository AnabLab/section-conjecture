import SectionConjecture.LogBound.SeedEstimates.ReturnedVelocity

/-!
# Returned derivatives in the arity of the actual tape

Use the dimension equality defining `chartIndex` to transport the
ordinary flag. The power series supplied by the translated chart
already have the required variables and need no substitution.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound

namespace PeriodFlags.FlagData

def inArity {K : Type} [Field K] [CharZero K] {h n : ℕ} (dim : h = n)
    (S : FlagData K n) : FlagData K h := dim.symm ▸ S

theorem inArity_y {K : Type} [Field K] [CharZero K] {h n : ℕ} (dim : h = n)
    (S : FlagData K n) (i : Fin h) : (S.inArity dim).y i = S.y (finCongr dim i) := by
  subst h
  rfl

end PeriodFlags.FlagData

namespace SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

open SAV AV Vertical InverseChart FormalExtension MvPowerSeries
open TorusCharts PeriodFlags TorusExpansion TorusExpansion.ComplexGraph
open TorusSamples JointPlan.Centres
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.RankCircuits.EC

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
      C ((U.atCentre a).centre ((U.atCentre a).y (finCongr dim i)).val) + X i)
    {p : Fin r → MvPowerSeries (Fin h) k}
    (hp : Presents s e p (W.family.map F
      ((U.atCentre a).fullPoint - W.family.map (Algebra.ofId k _) T)))
    (ι : B.A →+* A)
    (overlap : ∀ x y, U.toField hh hinj x = B.val y → algebraMap (Localization.Away U.h) A x = ι y)
    (ψ : k →+* ℂ) (δ : V → PowerSeries ℂ)
    {rad : Fin h → ℝ}
    (hc : ∀ l, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l)))))
    (hu : ∀ x, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (F x)))

include hlie hD hF hp overlap hc hu

set_option maxHeartbeats 400000 in
theorem returned_velocity_at_arity (q : A →+* ℂ) (φ : B.A →+* ℂ) (atDesk : q.comp ι = φ)
    (b₀ : Reserved.Sample slots) (t₀ : Unit → ℂ)
    (sample : b₀.log = shiftedLog δ slots
      (fun l => MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l)))) t₀)
    (hx : (fun i => TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl i))) ∈ (World.inf (RingEquiv.refl ℂ)).disc rad)
    (atScalar : ∀ x, q (algebraMap (Localization.Away U.h) A x) =
      (World.inf (RingEquiv.refl ℂ)).sum (MvPowerSeries.map ψ (F x)) (fun i => TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl i)))) :
    (∀ i, φ (c.entry (.inl i)) = ψ ((U.atCentre a).centre ((U.atCentre a).y (finCongr dim i)).val) +
      TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl i))) ∧
    ∃ η : B.A →+* MvPowerSeries (Fin h) ℂ, constantCoeff.comp η = φ ∧
      (∀ i, η (c.entry (.inl i)) = C (φ (c.entry (.inl i))) + X i) ∧
      (∀ j l, jetPartial j (b₀.log l) = η (c.logEntry j l)) ∧
      ArcVelocity slots b₀.delta (fun j l => η (c.logEntry j l)) := by
  subst h
  refine ⟨?_, returned_velocity a E c P hlie hD F hF hp ι q φ atDesk overlap ψ b₀ δ t₀
    sample hc hu hx atScalar⟩
  intro i
  let z := fun j => ((U.atCentre a).y j).val
  have coord : U.toField hh hinj (z i) = B.val (c.entry (.inl i)) := by
    dsimp only [z]
    rw [U.atCentre_unit, U.toField_algebraMap, c.value] <;> rfl
  have eq := (sample_residue (U.atCentre a).centre F z hF ψ hx
    (q.comp (algebraMap (Localization.Away U.h) A)) atScalar).2 i
  rw [← atDesk]
  exact (congrArg q (overlap _ _ coord).symm).trans eq

end SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
end SectionConjecture.LogBound
