import SectionConjecture.LogBound.MarkedCharts.Simultaneous

/-!
# The common Betti path

At infinity in trmark 397–425 use the path in the chart itself for
every named factor. The solution of each algebra can be checked by
ordinary continuity on that chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems EtalePathAction

attribute [local instance] etaleAnFacts

variable {R T : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    [TopologicalSpace T] (f : T → R →+* ℂ)
    (hf : ∀ r, Continuous (fun t => f t r)) {x y : T}

/-- The actual path of the base chart, independent of the level. -/
def betti (hf : ∀ r, Continuous (fun t => f t r)) (p : Path.Homotopic.Quotient x y) :
    Line (f x) (f y) :=
  Arch.path (X := Sp R) ⟨fun t => Sp.pt (f t),
    Sp.continuous_pt_iff.mpr (by simpa only [Sp.toRingHom_pt] using hf)⟩ p

/-- Every continuously lifted marking is carried by that same path. -/
theorem betti_sol (p : Path.Homotopic.Quotient x y)
    {A : Type} [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    (s : ∀ t, Sol (f t) A) (hs : ∀ a, Continuous (fun t => s t a)) :
    sol (betti f hf p) (s x) = s y := by
  let g : C(T, (Sp R).pt ℂ) := ⟨fun t => Sp.pt (f t),
    Sp.continuous_pt_iff.mpr (by simpa only [Sp.toRingHom_pt] using hf)⟩
  exact congrArg (read (f y)) (Arch.path_trSol g p
    (fun t => (read (f t)).symm (s t)) hs)

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
