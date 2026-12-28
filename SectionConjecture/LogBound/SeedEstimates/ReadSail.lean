import SectionConjecture.LogBound.SeedEstimates.CapTransport

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- Reading the actual sheet on a projected line commutes with carrying
the sheet along the given path of marked points. -/
theorem read_sail {Z : Hall} {x y : Z.Mark} (γ : _root_.Path x y)
    {B F T : Type} [CommRing B] [CommRing F] [CommRing T]
    [ConnectedSpace (PrimeSpectrum B)]
    [Algebra Z.A T] [Algebra.Etale Z.A T] [Module.Finite Z.A T]
    [Algebra B F] [Algebra.Etale B F] [Module.Finite B F]
    (line : B →+* Z.A) (read : F →+* T)
    (sq : read.comp (algebraMap B F) = (algebraMap Z.A T).comp line)
    {a b : B →+* ℂ} (p : _root_.Path a b)
    (along : ∀ t, (Z.eval (γ t)).comp line = p t)
    (s : Sol (Z.eval x) T) (u : Sol a F)
    (same : u.toRingHom = s.toRingHom.comp read) :
    (EtalePathAction.sol (sail p) u).toRingHom =
      ((Z.sail ((Path.Homotopic.Quotient.mk γ).map Z.loc)).sol s).toRingHom.comp read := by
  have i : (Z.loc x).toRingHom.comp line = a := by
    have h := along 0
    rw [γ.source, p.source] at h
    exact h
  have j : (Z.loc y).toRingHom.comp line = b := by
    have h := along 1
    rw [γ.target, p.target] at h
    exact h
  let q := (γ.map Z.loc.continuous).map (Tangent.forget Z).continuous
  have h1 : send line i j (sail q) = sail p := send_sail line i j q p along
  have h2 : sail q = Z.sail ((Path.Homotopic.Quotient.mk γ).map Z.loc) := sail_forget Z _
  have key := EtalePathAction.natural line (Tangent.seat line i) (Tangent.seat line j) read sq
    (sail q) u s same
  rw [← h1, ← h2]
  exact key

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
