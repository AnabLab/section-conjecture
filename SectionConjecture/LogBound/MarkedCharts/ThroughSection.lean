import SectionConjecture.LogBound.MarkedCharts.ChartEnd

/-!
# Continue a nominated full section on the chosen chart

The section on the intersection of the two convergence rings is taken
before projection to the issued chart. Transport it by the same chosen
line used for the point roots.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors.ChartEnd

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems TorusCharts.LevelMarkings EtalePathAction
open VolumeComparison Puiseux Arith PadicSchanuel Radicals ArcGates

variable {R I K J : Type} [CommRing R] [Field K] [Fintype J]
    {u : I → Rˣ} {a : R →+* K} {v : Option Nat.Primes} {σ : K →+* completedAt v}
    [ConnectedSpace (PrimeSpectrum R)]
    {A : Type} [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]

private theorem at_centre {x y z : R →+* ℂ} (e : x = y) (p : Line x z)
    (s : Sol y A) (t : Sol x A) (h : ∀ r, s r = t r) :
    sol (fromBase e p) s = sol p t := by
  subst y
  rw [show s = t from Sol.ext h]
  rfl

variable (E : ChartEnd u a σ J) (τ : completedAt v →+* ℂ)

/-- The initial and final tests refer to the very same full section.
In particular the conclusion requires no surjectivity of the map from
the coordinate ring of the wire to that of the frame torsor. -/
theorem through_section (p : E.Above τ) (t : Sol a A) (s : Sol E.ρ A)
    {z : R →+* ℂ} (g : Sol z A)
    (first : ∀ r, σ (t r) = eval σ E.z (s r).val)
    (last : ∀ r, τ (eval σ E.w (s r).val) = g r) :
    (sol (E.project τ p) (t.map (τ.comp σ))).toRingHom = g.toRingHom := by
  let B := absoluteRing σ E.z ⊓ absoluteRing σ E.w
  let x := atParameter τ (inf_le_left : B ≤ absoluteRing σ E.z)
  let y := atParameter τ (inf_le_right : B ≤ absoluteRing σ E.w)
  let : IsDomain (Puiseux J K) := HodgeBounds.CompositeHeights.coreDomain J K
  have h := (at_centre (E.start τ) (restrictLine E.ρ p) (t.map (τ.comp σ)) (s.map x)
    (fun r => congrArg τ (first r))).trans (restrictLine_sol E.ρ x y p A s)
  exact (congrArg Sol.toRingHom h).trans (RingHom.ext last)

end SectionConjecture.LogBound.MarkedCharts.LevelFactors.ChartEnd
