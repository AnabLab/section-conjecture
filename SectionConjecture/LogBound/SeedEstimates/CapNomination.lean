import SectionConjecture.LogBound.SeedEstimates.RoomCap
import SectionConjecture.LogBound.SeedEstimates.CapTransport

/-!
# The starting sheet before either angle is chosen

Trmark 155–174, 187–220. Pull the capped reference point back to the
algebraic centre along the passive displacement. Descend that very
point, then take its formal lift and compare with the issued marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Transport.PeriodCalibration HodgeBounds PuiseuxBounds FourierGates
open VolumeComparison Puiseux ArchSlice TraceCharts MarkedCharts

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} (r : Room w.S.c w.M.F w.M.e)

/-- A point over the embedded algebraic centre descends through the
given embedding. The equations cut out the same point in each coordinate. -/
theorem descend (y : r.E →+* ℂ)
    (hy : y.comp r.rail = Polynomial.eval₂RingHom (σ.comp w.M.q) 0) :
    ∃ δ : r.E →+* qbar, r.Over w.M.q δ ∧ σ.comp δ = y := by
  obtain ⟨a, ha⟩ := r.center w.M.clear
  let b := a.comp (algebraMap r.D r.E)
  have comm : y.comp (algebraMap r.D r.E) = σ.comp b := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (shade w.S.C w.S.c w.M.e))
    change y.comp r.rail = σ.comp (a.comp r.rail)
    rw [hy, show a.comp r.rail = _ from ha]
    exact Polynomial.ringHom_ext (fun c => by simp) (by simp)
  have hr (x : r.E) : y x ∈ σ.range := by
    have eq : (y.comp (algebraMap r.D r.E)).IsIntegralElem (y x) :=
      RingHom.IsIntegralElem.map (Algebra.IsIntegral.isIntegral x) y
    rw [comm] at eq
    obtain ⟨p, hp, he⟩ := eq
    refine (IsAlgClosed.splits (p.map b)).mem_range_of_isRoot (hp.map b).ne_zero ?_
    rw [Polynomial.IsRoot.def, Polynomial.map_map, Polynomial.eval_map]
    exact he
  let e := RingEquiv.ofBijective σ.rangeRestrict
    ⟨fun _ _ h => σ.injective (congrArg Subtype.val h), σ.rangeRestrict_surjective⟩
  let δ := e.symm.toRingHom.comp (y.codRestrict σ.range hr)
  have he : σ.comp δ = y := RingHom.ext fun x =>
    congrArg Subtype.val (e.apply_symm_apply (y.codRestrict σ.range hr x))
  refine ⟨δ, ?_, he⟩
  change δ.comp r.rail = Polynomial.eval₂RingHom w.M.q 0
  rw [← show a.comp r.rail = _ from ha]
  exact RingHom.ext fun P => σ.injective
    ((RingHom.congr_fun he (r.rail P)).trans
      (RingHom.congr_fun comm (algebraMap (Polynomial w.S.A) r.D P)))

/-- The base path from the algebraic centre to the displaced point on the face.
The point ξ is obtained by backing up h₀ from m₀, applying φ and restricting by cap. -/
theorem nominate [ConnectedSpace (PrimeSpectrum r.D)] (ξ : r.E →+* ℂ)
    (π : unitInterval → r.D →+* ℂ)
    (centre : w.r.centre 0 = w.S.c) (arc : w.r.arc 0 = Polynomial.X)
    (cont : Continuous π)
    (zero : (π 0).comp (algebraMap (Polynomial w.S.A) r.D) =
      Polynomial.eval₂RingHom (σ.comp w.M.q) 0)
    (last : ξ.comp (algebraMap r.D r.E) = π 1) :
  ∃ (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ) (g : w.M.G),
    let M := RoomEndpoint.liftThrough w.M w.U r δ hδ
    w.M.F.push g (w.γ 0).1 = M.marking ∧
      ((∀ t, Inside (w := w) M (displacement w
        ((π t).comp (algebraMap (Polynomial w.S.A) r.D)))) →
      ∀ f, eval σ (displacement w (ξ.comp r.rail)) (RoomEndpoint.series M f) = ξ f) := by

  let p : Path (π 0) (π 1) := ⟨⟨π, cont⟩, rfl, rfl⟩
  let target : Sol (π 1) r.E := ⟨ξ, RingHom.congr_fun last⟩
  let s := (EtalePathAction.sol (sail p)).symm target
  obtain ⟨q, -, finish, hq, hbase⟩ := track_sail p s
  have end_eq : q 1 = ξ := finish.trans
    (congrArg Sol.toRingHom ((EtalePathAction.sol (sail p)).apply_symm_apply target))
  have rail (t) : (q t).comp r.rail =
      (π t).comp (algebraMap (Polynomial w.S.A) r.D) :=
    RingHom.ext fun P => hbase t _
  obtain ⟨δ, hδ, he⟩ := descend (w := w) r (q 0) ((rail 0).trans zero)
  let M := RoomEndpoint.liftThrough w.M w.U r δ hδ
  obtain ⟨g, hg, -⟩ := Wire.Letters.initial_shift w centre arc ⟨M.marking, M.isMixed⟩
  refine ⟨δ, hδ, g, hg, fun hi => ?_⟩
  rw [← end_eq]
  refine continue_eval (w := w) M q hq (fun t => ?_) ?_
  · change Inside (w := w) M (displacement w ((q t).comp r.rail))
    rw [rail]
    exact hi t
  · intro f
    have orig : displacement w ((q 0).comp r.rail) = 0 := by
      rw [rail, zero]
      funext i
      cases i <;> simp [displacement]
    change eval σ (displacement w ((q 0).comp r.rail)) (RoomEndpoint.series M f) = q 0 f
    rw [orig, TaylorPoint.eval_zero_point, RoomEndpoint.series, RingHom.comp_apply,
      show (0 : w.U.Var → ℤ) = Sew.extend w.U.Var 0 from (map_zero _).symm,
      coeff_sew, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (congrArg σ (RoomEndpoint.constantCoeff_liftThrough w.M w.U r δ hδ f)).trans
      (RingHom.congr_fun he f)

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
