import SectionConjecture.LogBound.SeedEstimates.MovingDiagram
import SectionConjecture.LogBound.SeedCategory.RayTests
import SectionConjecture.LogBound.SeedCategory.PlanColumns

/-!
# The charts of a fixed ordinary plan

Use the actual seed in each position of the input list. Repeated
occurrences keep their own positions. The ordered tree and its
top-level cut are fixed before specializing any coefficient.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport SeedCategory GenericArcs Pivot
open scoped LaurentSeries Classical

variable {R P ι : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
  {n : FI} {B : P → PointComparison n}
  {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

/-- Both rays use the same presentation of the same marked return.
All indices and operations are those of the supplied seed. -/
inductive Seed.Charts (φ : P → R →+* ℂ) :
    {n : FI} → {B : P → PointComparison n} →
    {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n} →
    Seed R P n B Y → Type 1
  | pair {n : FI} {H : HodgeEstimate n} {j : P → EmbeddingReturn H.B.D}
      {g : GaugeAt φ H j} (c : Formula g) (i k : H.ι) (s t : R) :
      Charts φ (Seed.pair n H j
        (faceArc c.frame (c.conn i) g.f i s g.e) (faceArc c.frame (c.conn k) g.f k t g.e))
  | unit : Charts φ Seed.unit
  | plus {i j : FI} {X Y F G} {a : Seed R P i X F} {b : Seed R P j Y G}
      (x : Charts φ a) (y : Charts φ b) : Charts φ (.plus a b)
  | tensor {i j : FI} {X Y F G} {a : Seed R P i X F} {b : Seed R P j Y G}
      (x : Charts φ a) (y : Charts φ b) : Charts φ (.tensor a b)
  | dual {i : FI} {X F} {a : Seed R P i X F} (x : Charts φ a) : Charts φ (.dual a)

namespace Seed.Charts

variable {a : Seed R P n B Y} (h : Seed.Charts φ a)

def tests : Set R := by
  induction h with
  | pair c _ _ s t => exact c.tests s t
  | unit => exact ∅
  | plus _ _ u v | tensor _ _ u v => exact u ∪ v
  | dual _ u => exact u

theorem finite : h.tests.Finite := by
  induction h with
  | pair c _ _ s t => exact c.finite_tests s t
  | unit => exact Set.finite_empty
  | plus _ _ u v | tensor _ _ u v => exact u.union v
  | dual _ u => exact u

include h in
theorem onChart [Algebra ℚ R] : a.OnChart := by
  induction h with
  | @pair _ _ _ g c i k s t =>
    exact ⟨OrdinaryFuel.of_face c.frame (c.conn i) g.f i s g.e g.unit,
      OrdinaryFuel.of_face c.frame (c.conn k) g.f k t g.e g.unit⟩
  | unit => exact True.intro
  | plus _ _ u v | tensor _ _ u v => exact ⟨u, v⟩
  | dual _ u => exact u

end Seed.Charts

variable [Finite ι] (D : Bare R P ι) (d : Plan D.φ D.root.n D.root.shot D.root.flag)

/-- Ordered occurrences, even when two inputs have identical values. -/
structure Bare.Charts where
  exhibits : D.Exhibits d
  atInput : ∀ i : Fin d.inputs.length, Seed.Charts D.φ (d.inputs.get i).seed

namespace Bare.Charts

variable {D d} (c : D.Charts d)

/-- The finite list is for every position in the given tree, before
any choice of a mark or evaluation. -/
def tests : Set R := ⋃ i, (c.atInput i).tests

theorem finite : c.tests.Finite :=
  Set.finite_iUnion fun i => (c.atInput i).finite

include c in
theorem onChart [Algebra ℚ R] (s : Input R P) (hs : s ∈ d.inputs) : s.seed.OnChart := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hs
  exact (c.atInput i).onChart

include c in
theorem ordinary [Algebra ℚ R] (s : Input R P) (hs : s ∈ D.inputs) :
    OrdinaryFuel s.flag := by
  rw [← c.exhibits.inputs] at hs
  exact s.seed.ordinary (c.onChart s hs)

include c in
theorem columns [Algebra ℚ R] [IsNoetherianRing R] :
    FiniteSteps D.root.flag ∧ ∀ j, HasColumns D.root.flag j :=
  d.columns c.onChart

end Bare.Charts
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
