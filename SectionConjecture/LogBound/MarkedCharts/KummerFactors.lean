import SectionConjecture.LogBound.MarkedCharts.LevelFactors
import SectionConjecture.LogBound.MarkedCharts.Simultaneous
import OAI.AlgebraicGeometry.ZilberPink.Tangent.Route
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer.LoopAction

/-!
# Root transport on a named factor of the common parameter space

For #2720, trmark 7–31. The path through the common parameter ring
acts on all the frame algebras. Project that same path to the Hall.
A root in any one of the algebras realizes the Kummer transport there.
Neither triviality of the cover nor equality of the evaluations is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix Polynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink EtalePathAction PeriodLemmas.Kummer
open LevelTorsors TorusCharts.LevelMarkings DyadicCover

variable {H : Hall} {R B : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    [CommRing B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B]
    (σ : H.A →+* R) {x y : R →+* ℂ} {s t : H.Mark}
    (hx : x.comp σ = H.eval s) (hy : y.comp σ = H.eval t) (γ : Line x y)

/-- The root can belong to a finite étale factor over the parameter
ring. Naturality then computes its transport on the original cover. -/
theorem moves_of_factor (P : EtRoot H.A) (a : Sol x B) (c : B)
    (hc : c ^ P.n = algebraMap R B (σ P.t)) :
    P.Moves (Tangent.send σ hx hy γ) (a c) (sol γ a c) := by
  let ρ := (algebraMap R B).comp σ
  let w := P.lift ρ c hc
  have e : a.toRingHom.comp ρ = H.eval s := by
    rw [← hx]
    exact RingHom.ext fun z => a.commutes (σ z)
  let d := (w.map a.toRingHom).ofEq e
  have eq := EtalePathAction.natural σ (Tangent.seat _ hx) (Tangent.seat _ hy) w.toRingHom
    (RingHom.ext w.commutes') γ d a rfl
  have root_eq : w P.root = c := P.lift_root ρ c hc
  refine ⟨(EtalePathAction.read (H.eval s)).symm d, ?_, ?_⟩
  · exact congrArg a root_eq.symm
  · exact (congrArg (sol γ a) root_eq.symm).trans (DFunLike.congr_fun eq P.root).symm

/-- Read the same long root on a shorter band. -/
theorem moves_of_long_factor {l b : ℕ} (hl : l ≤ b)
    (u : H.Aˣ) (a : Sol x B) (c : B) (hc : c ^ (2 ^ b : ℕ) = algebraMap R B (σ u)) :
    (cover 2 u l).Moves (Tangent.send σ hx hy γ)
      (a c ^ (2 ^ (b - l) : ℕ)) (sol γ a c ^ (2 ^ (b - l) : ℕ)) := by
  have eq : (c ^ (2 ^ (b - l) : ℕ)) ^ (2 ^ l : ℕ) = algebraMap R B (σ u) := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hl, hc]
  simpa only [map_pow] using
    moves_of_factor σ hx hy γ (cover 2 u l) a (c ^ (2 ^ (b - l) : ℕ)) eq

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
