import SectionConjecture.LogBound.SeedBridge.SharedPlan
import SectionConjecture.LogBound.SeedEstimates.IssuedDisplay

/-!
# A display for the two ordinary arguments

Retain the tests of the common sector, before the jet orders (trperiod
1129–1157). On a sufficiently late principal desk choose the integral
basis, weights and chart test before fixing any compact set of marks.
One window then applies to both returns and every level.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedBridge

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open SeedEstimates.CircleSeed.GeometricTree Ordinary PeriodFlags Filter
open Matrix HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open SeedCategory FormalFlags MarkedWires FlagInterpolation

universe z v v'

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D : Desk K}
    {n : FI} {Y : Panel 2 D n} {B : Matrix n Unit ℚ} {A : Matrix n Unit D.A}
    {h : ℕ} {V : Fin h → Panel 2 D (Fin 2)}
    {β : Fin h → Matrix (Fin 2) Unit ℚ} {u : Fin h → Matrix (Fin 2) Unit D.A}

/-- The chart denominator is selected after the finite set of tests.
The marks in W include their continuations on the universal cover. -/
theorem shared_display (curve : DetectedBox (n := n) Y B A)
    (logs : ∀ j, DetectedBox (n := FI.of (Fin 2)) (V j) (β j) (u j))
    (field : letI := D.val.toAlgebra; IsFractionRing D.A K) :
      let d := (⟨D, principal.self D⟩ : Subtype (principal D))
      let N : Generators d :=
        Listed D curve.system (.id D) (fun j => (logs j).system) (fun _ => .id D)
      ∀ tests : Tests N, SharedReturns N curve.system (.id D) →
        ∀ (T : FlagData K h) (a R : ℕ) (U : Panel 2 D (PeriodFlags.Ix h a R)),
          Built Y V U → U.matrix D.val = conn T a R →
          ∀ᶠ E : Subtype (principal D) in atTop,
            ∃ (i : d ≤ E) (s : LivePlan (admissible d tests.selection) E),
              Nonempty (CentralPlan (admissible d tests.selection) E
                ((⟨d, U⟩ : Object (principal D) (PeriodFlags.Ix h a R)).atDesk i) (flag T a R) s) ∧
              ∃ (r : ℕ) (π : MvPolynomial (Fin r) ℚ →+* E.1.A) (onto : Function.Surjective π),
                (s.table π onto).Exhibits s.plan ∧
                ∀ T₀ : Set E.1.A, T₀.Finite →
                ∃ (basis : GL s.root.n.α ℤ) (b₁ : GL s.root.n.α ℂ),
                  basis.val.map (Int.castRingHom ℂ) = b₁.val ∧
                ∃ wt : s.root.n.α → ℤ,
                  s.root.weight.map (basis.val.map (Int.castRingHom ℚ)) = std (-wt) ∧
                let f := (Pass.id D).comp (Desk.arrow (show D ≤ E.1 from i))
                ∃ (cap mref : ℕ) (r₀ : D.A) (x : E.1.A), mref ≤ cap ∧ f.Inlet r₀ ∧
                  HomeOn curve.system r₀ ∧ x ≠ 0 ∧
                ∃ (N₀ m₀ : ℕ) (e : Fin m₀ ≃ s.root.n.α) (degrees : Fin m₀ → ℤ),
                ∀ W : Set E.1.Mark, W.Nonempty → IsCompact W → (∀ t ∈ W, E.1.eval t x ≠ 0) →
                ∃ win : (s.table π onto).Window s.plan, (∃ hm : win.m = m₀,
                  win.order = (finCongr hm).trans e ∧ win.deg = degrees ∘ finCongr hm) ∧
                  win.W = {v | v.y ∈ W} ∧ win.b = b₁ ∧ win.N = N₀ ∧ win.Specializes ∧
                  win.SourceGoal ∧ LivePlan.IssuedOn.{z,v,v'} (B := tests) (Z := curve.system)
                    s W win wt cap mref f r₀ T₀ := by
  intro d N tests share
  have plans := (shared_plan_of_tests (D := D) (n := n) curve logs field tests share).2
  intro T a R U built matrix
  filter_upwards [plans T a R U built matrix] with E ev
  obtain ⟨i, s, central, r, π, onto, displays⟩ := ev
  exact ⟨i, s, central, r, π, onto, displays, fun T₀ fin =>
    LivePlan.issued_display.{z,v,v'} (B := tests) s π onto curve.good share
      Hom.Principal.id i T₀ fin⟩

end SectionConjecture.LogBound.SeedBridge
