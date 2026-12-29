import SectionConjecture.LogBound.SeedEstimates.GeometricTree
import OAI.NumberTheory.Transcendence.Shared.TaylorSeries

/-!
# Analytic continuation of the ordered plan on a punctured disk

Part 4 of #2721, trmark 95–161 and the Addendum, Proposition `prop:moving` (M3).
At one complex mark we compare the Laurent and punctured families before specialization.
The mark can be the endpoint of an analytic displacement. At each input the Taylor
identity concerns its own de Rham flag. The period matrix sends it to Betti coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape push pull std)
open Filter Topology
open scoped PowerSeries LaurentSeries

/-- Entrywise Taylor expansion at zero, viewed over the Laurent field. -/
def laurentMatrix {J L : Type} (U : ℂ → Matrix J L ℂ) : Matrix J L ℂ⸨X⸩ :=
  Matrix.of fun i j => algebraMap ℂ⟦X⟧ ℂ⸨X⸩ (taylorSeries 0 (fun z => U z i j))

/-- Analytic columns in Betti coordinates for a single filtration step. The same
columns, transported back by the period matrix and expanded at zero, generate the
Laurent step in de Rham coordinates. There is no condition on their values at zero. -/
def CommonColumns {I : Type} [Fintype I] [DecidableEq I] (L : GL I ℂ)
    (Y : ModuleFlag ℂ⸨X⸩ I) (G : ℂ → Tape ℂ I) (j : ℤ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (A : ℂ → Matrix I J ℂ),
    (∀ a b, AnalyticAt ℂ (fun z => A z a b) 0) ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), G z j = LinearMap.range (A z).mulVecLin) ∧
    Y j = LinearMap.range (laurentMatrix (fun z => L⁻¹.val * A z)).mulVecLin

variable {R P : Type} [CommRing R] [Tangent.Current]

/-- Realize the punctured family in Betti coordinates at an ordinary mark.
Each leaf is a Taylor comparison in its own de Rham frame. Each internal edge uses
the rational action of the very same arrow. Only values away from zero enter the comparison. -/
inductive Puncture {φ : P → R →+* ℂ} (p : P) :
    {n : FI} → {B : P → PointComparison n} →
    {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n} →
    Plan φ n B Y → (ℂ → Tape ℂ n) → Prop
  | fuel (s : Input R P) (d : s.n → ℤ) (U : ℂ → Matrix s.n s.n ℂ)
      (ha : ∀ i j, AnalyticAt ℂ (fun z => U z i j) 0)
      (ht : s.flag ℂ (φ p) = framed (laurentMatrix U) d) :
      Puncture p (Plan.fuel (φ := φ) s)
        (fun z => push ((s.shot p).P.val * U z) (std d))
  | plus {i j : FI} {X Y F G} {a : Plan φ i X F} {b : Plan φ j Y G} {A C}
      (left : Puncture p a A) (right : Puncture p b C) :
      Puncture p (a.plus b) (fun z => ModuleFlag.plus (A z) (C z))
  | map {i j : FI} {X Y F} {a : Plan φ i X F} {A}
      (f : Arrow R i j) (h : f.agrees φ X Y) (hs : Function.Surjective f.betti.mulVec)
      (child : Puncture p a A) :
      Puncture p (a.map f h hs) (fun z => push (f.betti.map (algebraMap ℚ ℂ)) (A z))
  | comap {i j : FI} {X Y G} {a : Plan φ j Y G} {A}
      (f : Arrow R i j) (h : f.agrees φ X Y) (hi : Function.Injective f.betti.mulVec)
      (child : Puncture p a A) :
      Puncture p (a.comap f h hi) (fun z => pull (f.betti.map (algebraMap ℚ ℂ)) (A z))

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
