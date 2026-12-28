import SectionConjecture.LogBound.SeedEstimates.IssuedReturn
import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Solutions

/-!
# Tracking a prescribed solution through the cap

Trmark 155–174. Use the reverse implication of the analytic track
criterion underlying OAI's Transit.tracks. Naturality identifies the
restriction of the transported open point before any sheet is evaluated.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

attribute [local instance] etaleAnFacts

/-- Lift a path to the finite étale level through its given initial solution. -/
theorem track_sail {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.Etale A B] [Module.Finite A B] [ConnectedSpace (PrimeSpectrum A)]
    {x y : A →+* ℂ} (p : Path x y) (s : Sol x B) :
    ∃ q : unitInterval → B →+* ℂ, q 0 = s.toRingHom ∧
      q 1 = (EtalePathAction.sol (sail p) s).toRingHom ∧
      (∀ f, Continuous (fun t => q t f)) ∧ ∀ t a, q t (algebraMap A B a) = p t a := by
  let u := (EtalePathAction.read x).symm s
  obtain ⟨v, hv⟩ := (PeriodRelations.FiniteMeasurement.track_iff pointSeat p u
    ((sail p).trSol u)).mpr rfl
  refine ⟨fun t => (EtalePathAction.read _ (v t)).toRingHom, RingHom.ext fun f => ?_,
    RingHom.ext fun f => (hv f).2.2, fun f => (hv f).1,
    fun t a => (EtalePathAction.read _ (v t)).commutes a⟩
  exact (hv f).2.1

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    [Current] [ConnectedSpace (PrimeSpectrum E.A)] [ConnectedSpace (PrimeSpectrum W)]
    {b₀ b : R →+* ℂ} {u₀ u : W →+* ℂ} {a₀ a : Ray E.A} {φ : Transit.Move}

/-- Converse to Extension.arrive for the actual transported point. -/
theorem Extension.follows (C : Extension E) (h₀ : E.Runs a₀ b₀ u₀) (h : E.Runs a b u)
    (base : φ.comp b₀ = b) (m₀ : Sol u₀ C.K) :
    C.Follows h₀ h m₀ (EtalePathAction.sol (E.up h₀ h (via φ base)) m₀) φ := by
  let s := EtalePathAction.sol (sail h₀.path).symm (C.over m₀)
  have move : φ.comp (b₀.comp E.base) = b.comp E.base := by
    rw [← RingHom.comp_assoc, base]
  let v : Sol (b.comp E.base) C.J := EtalePathAction.sol (via φ move) s
  obtain ⟨q, start, last, cont, along⟩ := track_sail h.path v
  refine ⟨q, start.trans (EtalePathAction.sol_field (carrier φ move) s), last.trans ?_,
    cont, along⟩
  have eq := EtalePathAction.natural E.loc (seat _ rfl) (seat _ rfl)
    C.inc C.comm (E.up h₀ h (via φ base)) (C.over m₀) m₀ rfl
  refine Eq.trans ?_ eq
  change _ = (EtalePathAction.sol (send E.loc rfl rfl (E.up h₀ h (via φ base))) (C.over m₀)).toRingHom
  rw [E.loc_up, send_via, EtalePathAction.sol_trans, EtalePathAction.sol_trans]
  rfl

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
