import SectionConjecture.LogBound.TorusExpansion.RecenterChart
import SectionConjecture.LogBound.TorusExpansion.SamplePrimitive
import SectionConjecture.LogBound.InverseChart.Regular

/-!
# The velocity test on an actual marked sample

At the original centre use the regular fractions for the partials of
the chart logarithm. At the return test those same fractions against
the entries of the prescribed differential. The two expansions are
identified by the marked residue and the étale coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSamples.Reserved.Sample

open OAI.NumberTheory.RankCircuits.EC MvPowerSeries
open PeriodFlags JointPlan.Centres TorusExpansion TorusExpansion.ComplexGraph

variable {h : ℕ} {V : Type} {slots : (Fin h ⊕ Fin h) ↪ V} (b : Sample slots)
    {k E : Type} [Field k] [CommRing E] [Algebra k E]

set_option maxHeartbeats 400000 in
theorem regular_velocity (χ : E →ₐ[k] k) (F : E →ₐ[k] MvPowerSeries (Fin h) k)
    (z : Fin h → E) (het : (MvPolynomial.eval₂Hom (algebraMap k E) z).Etale)
    (hz : ∀ i, F (z i) = C (χ (z i)) + X i)
    (ψ : k →+* ℂ) (log : Fin h → MvPowerSeries (Fin h) k)
    (δ : V → PowerSeries ℂ) (t : Unit → ℂ)
    (sample : b.log = shiftedLog δ slots (fun l => MvPowerSeries.map ψ (log l)) t)
    {r : Fin h → ℝ}
    (hc : ∀ l, (World.inf (RingEquiv.refl ℂ)).Converges r (MvPowerSeries.map ψ (log l)))
    (hu : ∀ a, (World.inf (RingEquiv.refl ℂ)).Converges r (MvPowerSeries.map ψ (F a)))
    (hx : (fun i => value δ t (slots (.inl i))) ∈ (World.inf (RingEquiv.refl ℂ)).disc r)
    (ρ : E →+* MvPowerSeries (Fin h) ℂ) (inj : Function.Injective ρ)
    (base : ∀ a, ρ (algebraMap k E a) = C (ψ a))
    (coords : ∀ i, ρ (z i) = C (ψ (χ (z i)) + value δ t (slots (.inl i))) + X i)
    (centre : ∀ a, constantCoeff (ρ a) = (World.inf (RingEquiv.refl ℂ)).sum (MvPowerSeries.map ψ (F a))
      (fun i => value δ t (slots (.inl i))))
    (ω : Fin h → Fin h → MvPowerSeries (Fin h) ℂ)
    (regular : ∀ j l, ∃ q : InverseChart.Regular χ,
      F q.den * pderiv j (log l) = F q.num ∧ ρ q.den * ω j l = ρ q.num) :
    (∀ j l, jetPartial j (b.log l) = ω j l) ∧ ArcVelocity slots b.delta ω := by
  let u := (MvPowerSeries.map ψ).comp F.toRingHom
  have conv : ∀ a, (World.inf (RingEquiv.refl ℂ)).Converges r (u a) := hu
  have hbase (a : k) : u (algebraMap k E a) = C (ψ a) := by
    change MvPowerSeries.map ψ (F (algebraMap k E a)) = _
    rw [F.commutes, ← c_eq_algebraMap, map_C]
  have hcoords (i) : u (z i) = C (ψ (χ (z i))) + X i := by
    change MvPowerSeries.map ψ (F (z i)) = _
    rw [hz, map_add, map_C, map_X]
  have same := recenterHom_eq conv hx (algebraMap k E) z het ψ
    (fun i => ψ (χ (z i))) hbase hcoords ρ base coords centre
  have partials (j l : Fin h) : jetPartial j (b.log l) = ω j l := by
    obtain ⟨q, hq, hω⟩ := regular j l
    have eq : u q.den * pderiv j (MvPowerSeries.map ψ (log l)) = u q.num := by
      rw [pderiv_map]
      exact (map_mul (MvPowerSeries.map ψ) (F q.den) (pderiv j (log l))).symm.trans
        (congrArg (MvPowerSeries.map ψ) hq)
    have nz : ρ q.den ≠ 0 := (map_ne_zero_iff _ inj).mpr fun e =>
      q.nz (by rw [e, map_zero])
    change pderiv j (b.log l) = _
    rw [sample, shiftedLog, map_sub, pderiv_C, sub_zero]
    exact recenter_partial_of_fraction conv hx j (hc l) q.den q.num eq ρ same nz _ hω
  refine ⟨partials, b.arcVelocity_of_subst ω ?_⟩
  intro j l
  rw [partials]

end SectionConjecture.LogBound.TorusSamples.Reserved.Sample
