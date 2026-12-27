import SectionConjecture.LogBound.SeedEstimates.RoomCap
import SectionConjecture.LogBound.SeedEstimates.CapTransport
import SectionConjecture.LogBound.MarkedCharts.RootTransport
import SectionConjecture.LogBound.LocalSplitting.Substitution

/-!
# Reading the nominated sheet at the prescribed winding

Trmark 155–174 and 187–220. The full logarithm divided by the root
order gives the issued cusp argument. Evaluate the same formal sheet
along the actual capped path, then restrict to its punctured open.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit HodgeBounds
open DiagramBounds FourierGates VolumeComparison Puiseux ArchSlice
open TraceCharts MarkedCharts LocalSplitting Specialize
open scoped Alphabet

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {C : Extension E} {b₀ b : R →+* ℂ} {u₀ u : W →+* ℂ} {a₀ a : Ray E.A}
    {φ : Transit.Move} {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : ArchSlice.Wire L ℓ σ}

open RoomCap
open scoped Real

private theorem exp_angle (a : ℝ) (d : ℕ+) (t : Circle) :
    Puiseux.q ((HodgeMetric.logRay a +
      ((((d : ℕ) * Complex.arg (t : ℂ)) / (2 * π) : ℝ) : ℂ)) / ((d : ℕ) : ℂ)) =
    (Real.exp (-(a / (d : ℕ))) : ℂ) * (t : ℂ) := by
  have hd : ((d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast d.pos.ne'
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Puiseux.q, HodgeMetric.logRay_def, Complex.ofReal_exp]
  push_cast
  have he : Complex.exp ((Complex.arg (t : ℂ) : ℂ) * Complex.I) = t := by
    simpa using Complex.norm_mul_exp_arg_mul_I (t : ℂ)
  refine Eq.trans ?_ (congrArg (fun y => Complex.exp (-((a : ℂ) / ((d : ℕ) : ℂ))) * y) he)
  rw [← Complex.exp_add]
  congr 1
  field_simp
  linear_combination (a : ℂ) * (Complex.I_sq)

/-- The angular term is multiplied by the full order before dividing the logarithm. -/
theorem Source.AtAngles.root {x θ : Circle} {s τ : ℂ}
    (angles : Source.AtAngles ℓ x θ s τ) (w : ArchSlice.Wire L ℓ σ) :
    Puiseux.q (τ / ((ℓ.d : ℕ) : ℂ)) = subPt w.s σ (w.palette (pair x θ)) none := by
  rw [angles.2, exp_angle, subPt, ite_eq_right w.fits.kept, ← w.cusp, w.active]
  rfl

/-- Root and passive coordinates at the issued point on the ordered chart. -/
theorem endpoint_displacement {x θ : Circle} {s τ : ℂ}
    (angles : Source.AtAngles ℓ x θ s τ) (h : E.Runs a b u)
    (rail : Polynomial w.S.A →+* E.A) (root : rail Polynomial.X = E.t)
    (wind : a.z 1 = τ / ((ℓ.d : ℕ) : ℂ))
    (coords : ∀ i, u (E.loc (rail (Polynomial.C (w.U.u i)))) =
      σ (w.M.q (w.U.u i)) + subPt w.s σ (w.palette (pair x θ)) (some i)) :
    displacement w ((h.path 1).comp rail) = subPt w.s σ (w.palette (pair x θ)) := by
  funext i
  cases i with
  | none =>
    let _ := E.loc.toAlgebra
    have := E.away
    have hu : a.point 1 E.t ≠ 0 := by
      rw [h.finish]
      exact ((IsLocalization.Away.algebraMap_isUnit E.t).map u).ne_zero
    change a.point 1 (rail Polynomial.X) = _
    rw [root, ← h.exp _ hu, wind, angles.root w]
  | some i =>
    simp only [displacement, h.path.target, RingHom.comp_apply, coords, add_sub_cancel_left]

variable [Current] [ConnectedSpace (PrimeSpectrum E.A)] [ConnectedSpace (PrimeSpectrum W)]
    {O : VariationTuple} {V : TensorPresentation O L.n} {l : w.Letters} {α : l.Program}
    {Z : Hall} {X : ArithmeticSystem 2 Z L.n} {integral : X.Integral}
    {tower : ArithmeticSystem.TorsorFrame integral} {n : ℕ} {h₀ : E.Runs a₀ b₀ u₀}

/-- Continue the nominated series on the fixed cap. The resulting point is the
transport of the original open sheet for every choice of the two angles. -/
theorem Source.evaluates_of_cap (d : Source C h₀ V tower n α)
    (M : w.M.RoomLift w.U) (nom : d.nom.1 = M.marking)
    (rail : Polynomial w.S.A →+* E.A) (root : rail Polynomial.X = E.t)
    (cap : M.r.E →+* C.J) (op : M.r.M →+* C.K)
    (closed : cap.comp M.r.rail = (algebraMap E.A C.J).comp rail)
    (punct : op.comp (algebraMap M.r.E M.r.M) = C.inc.comp cap)
    (read : op.comp M.r.take = d.lift.comp d.read)
    (base : φ.comp b₀ = b)
    (start : let centre := EtalePathAction.sol (sail h₀.path).symm (C.over d.m₀)
             let ξ := (φ.comp centre.toRingHom).comp cap
             ∀ f, eval σ (displacement w (ξ.comp M.r.rail))
               (RoomEndpoint.series M f) = ξ f) :
  ∀ (x θ : Circle) {s τ : ℂ}, Source.AtAngles ℓ x θ s τ →
    ∀ {u : W →+* ℂ} {a : Ray E.A} (h : E.Runs a b u),
    a.z 1 = τ / ((ℓ.d : ℕ) : ℂ) →
    (∀ i, u (E.loc (rail (Polynomial.C (w.U.u i)))) =
      σ (w.M.q (w.U.u i)) + subPt w.s σ (w.palette (pair x θ)) (some i)) →
    (∀ t, Inside (w := w) M (displacement w ((h.path t).comp rail))) →
    (∀ f, RunConv w.s σ (w.palette (pair x θ)) (M.marking f)) →
    d.Evaluates h x θ (EtalePathAction.sol (E.up h₀ h (via φ base)) d.m₀) φ := by
  intro x θ s τ angles u a h wind coords hi conv
  let m := EtalePathAction.sol (E.up h₀ h (via φ base)) d.m₀
  have follows : C.Follows h₀ h d.m₀ m φ := C.follows h₀ h base d.m₀
  refine ⟨follows, ?_⟩
  obtain ⟨q, first, last, cont, along⟩ := follows
  let v (t) := (q t).comp cap
  have eq (t) : (v t).comp M.r.rail = (h.path t).comp rail := by
    change ((q t).comp cap).comp M.r.rail = _
    rw [RingHom.comp_assoc, closed]
    exact RingHom.ext fun z => along t (rail z)
  have hinside (t) : Inside (w := w) M (displacement w ((v t).comp M.r.rail)) := by
    rw [eq]
    exact hi t
  have point := RoomCap.continue_eval (w := w) M v (fun z => cont (cap z)) hinside
    (by dsimp only [v]; rw [first]; exact start)
  have dest : (m.toRingHom.comp op).comp (algebraMap M.r.E M.r.M) = v 1 := by
    rw [RingHom.comp_assoc, punct]
    dsimp only [v]
    rw [last]
    rfl
  let z := w.palette (pair x θ)
  have end_eq : displacement w ((v 1).comp M.r.rail) = subPt w.s σ z := by
    rw [eq]
    exact endpoint_displacement angles h rail root wind coords
  have ends : Inside (w := w) M (subPt w.s σ z) := end_eq ▸ hinside 1
  have hit : RoomEndpoint.evalPoint M σ (subPt w.s σ z) ends.absolute =
      (m.toRingHom.comp op).comp (algebraMap M.r.E M.r.M) := by
    rw [dest]
    exact RingHom.ext fun f => by
      rw [RoomEndpoint.evalPoint_apply, ← end_eq]
      exact point f
  obtain ⟨hp, hm⟩ := LevelFactors.mark_from_puncture M.r (m.toRingHom.comp op)
  intro f
  have rooted : M.marking f ∈ w.s.Rooted := by
    rw [← nom, ← d.initial_shift]
    exact w.rooted 0 _
  have ha := absolute_subPt w.s (M.marking f) rooted (conv f).U (conv f).reg (conv f).maj
  have hpeg := hp
  rw [← hit] at hpeg
  have marks := (RoomEndpoint.mark_congr M.r hit hpeg hp).trans hm
  rw [nom, ((conv f).value rooted).2,
    RoomEndpoint.eval_marking_eq_mark M σ _ ends.absolute f ha hpeg, marks,
    RingHom.comp_assoc, read]
  rfl

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
