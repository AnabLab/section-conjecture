import SectionConjecture.LogBound.SeedEstimates.SeedTicket
import SectionConjecture.LogBound.SeedEstimates.IssuedCorner
import SectionConjecture.LogBound.SeedEstimates.CapNomination

/-!
# The issued closed sheet at the open vertex

Trmark 197–207, 257–266, 370–395. Start at the prescribed point of
the finite room, before inverting the root. Continue it along the
chosen path. Only the end of the path needs to be on the puncture.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit HodgeBounds PuiseuxBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts MarkedCharts LocalSplitting Specialize
open scoped Alphabet

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ} (r : Room w.S.c w.M.F w.M.e)
    (δ : r.E →+* qbar) (hδ : r.Over w.M.q δ)

local notation "M₀" => RoomEndpoint.liftThrough w.M w.U r δ hδ

/-- Extend the specified closed sheet using the given embedding. -/
def issuedFace (σ : qbar →+* ℂ) {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (δ : B →+* qbar) : Sol ((σ.comp δ).comp (algebraMap A B)) B :=
  ⟨σ.comp δ, fun _ => rfl⟩

variable [ConnectedSpace (PrimeSpectrum r.D)] {y : r.D →+* ℂ}

/-- The lift of this path evaluates the power series of the issued
sheet, including at any intermediate open radius. -/
theorem issued_along
    (p : _root_.Path ((σ.comp δ).comp (algebraMap r.D r.E)) y)
    (inside : ∀ t : unitInterval, Inside (w := w) M₀ (displacement w
      ((p t).comp (algebraMap (Polynomial w.S.A) r.D)))) :
    let b := (EtalePathAction.sol (sail p) (issuedFace (A := r.D) σ δ)).toRingHom
    ∀ f, eval σ (displacement w (b.comp r.rail)) (RoomEndpoint.series M₀ f) = b f := by
  obtain ⟨q, first, last, cont, along⟩ := track_sail p (issuedFace (A := r.D) σ δ)
  have rail (t) : (q t).comp r.rail = (p t).comp (algebraMap (Polynomial w.S.A) r.D) :=
    RingHom.ext fun a => along t _
  change q 0 = σ.comp δ at first
  dsimp only
  rw [← last]
  refine continue_eval (w := w) M₀ q cont (fun t => ?_) ?_
  · change Inside (w := w) M₀ (displacement w ((q t).comp r.rail))
    rw [rail]
    exact inside t
  · intro f
    have orig : displacement w ((q 0).comp r.rail) = 0 := by
      rw [first, RingHom.comp_assoc, show δ.comp r.rail = _ from hδ]
      funext i
      cases i <;> simp [displacement]
    change eval σ (displacement w ((q 0).comp r.rail)) (RoomEndpoint.series M₀ f) = q 0 f
    rw [orig, TaylorPoint.eval_zero_point, RoomEndpoint.series, RingHom.comp_apply,
      show (0 : w.U.Var → ℤ) = Sew.extend w.U.Var 0 from (map_zero _).symm,
      coeff_sew, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, first]
    exact congrArg σ (RoomEndpoint.constantCoeff_liftThrough w.M w.U r δ hδ f)

/-- On the open, the continued point reads the original zero vertex
with exactly the translation of the issued ticket. -/
theorem issued_on_open
    (p : _root_.Path ((σ.comp δ).comp (algebraMap r.D r.E)) y)
    (inside : ∀ t : unitInterval, Inside (w := w) M₀ (displacement w
      ((p t).comp (algebraMap (Polynomial w.S.A) r.D))))
    (i : Wire.Ticket w) (written : i.central.1 = (M₀).marking)
    (full : FullRoom r) (read : Reads r) (room : w.Room) (wet : w.Wet)
    {x θ : Circle} (m : r.M →+* ℂ)
    (tip : m.comp (algebraMap r.E r.M) =
      (EtalePathAction.sol (sail p) (issuedFace (A := r.D) σ δ)).toRingHom)
    (root : displacement w ((m.comp (algebraMap r.E r.M)).comp r.rail) =
      subPt w.s σ (w.palette (DiagramBounds.pair x θ))) :
    m.comp r.take = w.M.F.push i.step (Wire.lift wet x θ 0) := by
  have first := i.carries.trans written
  obtain ⟨ends, conv⟩ := at_mark (w := w) M₀ full read i.step first room (DiagramBounds.pair x θ)
  have point := issued_along (w := w) r δ hδ p inside
  dsimp only at point
  rw [← tip, root] at point
  have hit : RoomEndpoint.evalPoint M₀ σ _ ends.absolute =
      m.comp (algebraMap r.E r.M) :=
    RingHom.ext fun f => by rw [RoomEndpoint.evalPoint_apply]; exact point f
  obtain ⟨hp, hm⟩ := LevelFactors.mark_from_puncture r m
  have hpeg := hp
  rw [← hit] at hpeg
  have marks := (RoomEndpoint.mark_congr r hit hpeg hp).trans hm
  symm
  apply RingHom.ext
  intro f
  have rooted : (M₀).marking f ∈ w.s.Rooted := by
    rw [← first]
    exact w.rooted 0 _
  have ha := absolute_subPt w.s ((M₀).marking f) rooted (conv f).U (conv f).reg (conv f).maj
  change eval σ (w.palette (DiagramBounds.pair x θ)) (w.s.run ((w.M.F.push i.step (w.γ 0).1) f)) = _
  rw [first, ((conv f).value rooted).2,
    RoomEndpoint.eval_marking_eq_mark M₀ σ _ ends.absolute f ha hpeg]
  exact RingHom.congr_fun marks f

end SectionConjecture.LogBound.SeedEstimates.RootedSweep.RoomCap
