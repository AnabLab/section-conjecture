import SectionConjecture.LogBound.SeedEstimates.LogEntryFraction
import SectionConjecture.LogBound.SeedEstimates.SampleExpansion
import SectionConjecture.LogBound.TorusExpansion.SampleDifferential

/-!
# Velocity of the sampled branch at the marked return

Use the lift of the scalar expansion through the marking cover to
evaluate the logarithmic entries of the ordinary jet frame. The only
analytic comparison needed at the return is the residue of the scalar
chart, evaluated before recentering.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart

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

variable {d R : ℕ} {B : Desk K} {r : ℕ} {e : b.J ⊕ Fin n ≃ Fin r}
    {D : Module.Basis (Fin r) k W.E.total.ratLie} {lie : Fin r ↪ σ ⊕ Fin n}
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    {V : Type} {slots : ((Fin (n + (Vertical.model G).dim)) ⊕ (Fin (n + (Vertical.model G).dim))) ↪ V}

set_option maxHeartbeats 400000 in
theorem returned_velocity (E : Fin r ≃ (Fin (n + (Vertical.model G).dim)))
    {t : FrameData (U.flagData hh hinj (D.reindex E)) d R}
    (c : JetChart t B) (P : Primitive s e)
    (hlie : ∀ i, lie i = Sum.map b.index id (e.symm i)) (hD : CompatibleFrame s e D)
    (F : (Localization.Away U.h) →ₐ[k] MvPowerSeries (Fin (n + (Vertical.model G).dim)) k)
    (hF : ∀ i, F ((U.atCentre a).y i).val =
      C ((U.atCentre a).centre ((U.atCentre a).y i).val) + X i)
    {p : Fin r → MvPowerSeries (Fin (n + (Vertical.model G).dim)) k}
    (hp : Presents s e p (W.family.map F
      ((U.atCentre a).fullPoint - W.family.map (Algebra.ofId k _) T)))
    (ι : B.A →+* A) (q : A →+* ℂ) (φ : B.A →+* ℂ) (atDesk : q.comp ι = φ)
    (overlap : ∀ x y, U.toField hh hinj x = B.val y → algebraMap (Localization.Away U.h) A x = ι y)
    (ψ : k →+* ℂ) (b₀ : Reserved.Sample slots) (δ : V → PowerSeries ℂ) (t₀ : Unit → ℂ)
    (sample : b₀.log = shiftedLog δ slots
      (fun l => MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l)))) t₀)
    {rad : (Fin (n + (Vertical.model G).dim)) → ℝ}
    (hc : ∀ l, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (P.chartLog u p (lie (E.symm l)))))
    (hu : ∀ x, (World.inf (RingEquiv.refl ℂ)).Converges rad (MvPowerSeries.map ψ (F x)))
    (hx : (fun i => TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl i))) ∈ (World.inf (RingEquiv.refl ℂ)).disc rad)
    (atScalar : ∀ x, q (algebraMap (Localization.Away U.h) A x) =
      (World.inf (RingEquiv.refl ℂ)).sum (MvPowerSeries.map ψ (F x)) (fun i => TorusExpansion.ComplexGraph.value δ t₀ (slots (.inl i)))) :
    ∃ η : B.A →+* (MvPowerSeries (Fin (n + (Vertical.model G).dim)) ℂ), constantCoeff.comp η = φ ∧
      (∀ i, η (c.entry (.inl i)) = C (φ (c.entry (.inl i))) + X i) ∧
      (∀ j l, jetPartial j (b₀.log l) = η (c.logEntry j l)) ∧
      ArcVelocity slots b₀.delta (fun j l => η (c.logEntry j l)) := by
  let z := fun i => ((U.atCentre a).y i).val
  let χ := q.comp (algebraMap (Localization.Away U.h) A)
  obtain ⟨ρ, η, inj, hr, he, base, coords, chart, agree⟩ :=
    at_spread_return a c ι q overlap
  obtain ⟨hbase, hcoords⟩ := sample_residue (U.atCentre a).centre F z hF ψ hx χ atScalar
  refine ⟨η, he.trans atDesk, by rw [← atDesk]; exact chart, ?_⟩
  refine b₀.regular_velocity (U.atCentre a).centre F z (U.atCentre_etale a) hF ψ
    (fun l => P.chartLog u p (lie (E.symm l))) δ t₀ sample hc hu hx ρ inj
    (fun x => (base x).trans (congrArg C (hbase x))) ?_ ?_
    (fun j l => η (c.logEntry j l)) ?_
  · intro i
    exact (coords i).trans (congrArg (fun x => C x + X i) (hcoords i))
  · intro x
    exact (RingHom.congr_fun hr x).trans (atScalar x)
  · exact logEntry_fraction_reindex a E c P hlie hD F hF hp ρ η agree

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.JetChart
