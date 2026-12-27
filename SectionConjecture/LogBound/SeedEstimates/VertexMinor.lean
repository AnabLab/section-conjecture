import SectionConjecture.LogBound.SeedEstimates.DualMinor
import SectionConjecture.LogBound.SeedEstimates.GradedOpen
import SectionConjecture.LogBound.SeedEstimates.MinorPeriod
import SectionConjecture.LogBound.SeedEstimates.PlanWindow

/-!
# Estimates at individual vertices and arrows of the marked plan

A frame at each vertex includes its specialization at zero. The two frames
in a splitting estimate need only display the actual neighbouring flags on
the puncture. Bounds for the two marked periods give the estimate on the
same minor in the rational arrow's coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (std push)
open NodeFrame
open scoped LaurentSeries

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {n : FI} {B : P → PointComparison n}
    {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

/-- Order and degrees at one vertex. -/
structure Grading (n : FI) where
  m : ℕ
  i : Fin m ≃ n.α
  d : Fin m → ℤ

def PeriodBound (B : P → PointComparison n) (W : Set P) : Prop :=
  ∃ C : ℝ, ∀ p ∈ W, ∀ i j, ‖(B p).P.val i j‖ ≤ C ∧ ‖(B p).P⁻¹.val i j‖ ≤ C

def Plan.atVertex (d : Plan φ n B Y) (l : d.Charts) (g : Grading n)
    (u : d.Curves) (W : Set P) : Prop :=
  ∃ (r C : ℝ) (Φ : P → ℂ → Matrix (Fin g.m) (Fin g.m) ℂ),
    0 < r ∧ 0 < C ∧ FrameFamilyBounds W g.d Φ r C ∧
    ∀ p ∈ W, (∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
      d.horizontal l u p z = push (basisMap ℂ g.i) (push (Φ p z) (std g.d))) ∧
      Antitone (Y ℂ (φ p)).sp ∧
      (Y ℂ (φ p)).sp = push (basisMap ℂ g.i) (push (Φ p 0) (std g.d))

variable {i j : FI} {X : P → PointComparison i} {Z : P → PointComparison j}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ i}
    {G : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ j}

def Plan.atImage (a : Plan φ i X F) (f : Arrow R i j) (ag : f.agrees φ X Z)
    (epi : Function.Surjective f.betti.mulVec) (l : a.Charts)
    (t : MinorData i j) (u : a.Curves) (W : Set P) : Prop :=
  t.Onto W (a.horizontal l u) ((a.map f ag epi).horizontal l u)
    (fun p => f.dr.map (φ p)) ∧
  (PeriodBound X W → PeriodBound Z W →
    t.Onto W (a.read l u) ((a.map f ag epi).read l u)
      (fun _ => f.betti.map (algebraMap ℚ ℂ)))

def Plan.atInverse (a : Plan φ j Z G) (f : Arrow R i j) (ag : f.agrees φ X Z)
    (mono : Function.Injective f.betti.mulVec) (l : a.Charts)
    (t : MinorData j i) (u : a.Curves) (W : Set P) : Prop :=
  t.Into W (a.horizontal l u) ((a.comap f ag mono).horizontal l u)
    (fun p => f.dr.map (φ p)) ∧
  (PeriodBound Z W → PeriodBound X W →
    t.Into W (a.read l u) ((a.comap f ag mono).read l u)
      (fun _ => f.betti.map (algebraMap ℚ ℂ)))

private theorem Plan.read_all (b : Plan φ n B Y) (s : b.Charts) (v : b.Curves) :
    b.read s v = fun p z => push (B p).P.val (b.horizontal s v p z) :=
  funext fun p => funext (b.read_eq s v p)

variable [IsDomain R] [TopologicalSpace P] [Nonempty P]

def Plan.uniformly {T : Type} (a : Plan φ n B Y) (l : a.Charts)
    (test : T → a.Curves → Set P → Prop) : Prop :=
  ∃ x : R, x ≠ 0 ∧ ∃ t, ∀ W : Set P, W.Nonempty → IsCompact W →
    (∀ y, ContinuousOn (fun p => φ p y) W) → (∀ p ∈ W, φ p x ≠ 0) →
    ∀ u, a.covered l u W → test t u W

theorem Plan.vertex_bound (a : Plan φ n B Y) (l : a.Charts) :
    a.uniformly l (a.atVertex l) := by
  obtain ⟨x,hx,m,e,d,h⟩ := (a.onOpen l).window
  exact ⟨x,hx,⟨m,e,d⟩,h⟩

theorem Plan.image_bound (a : Plan φ i X F) (f : Arrow R i j) (ag : f.agrees φ X Z)
    (epi : Function.Surjective f.betti.mulVec) (l : a.Charts) :
    a.uniformly l (a.atImage f ag epi l) := by
  obtain ⟨x,hx,t,h⟩ := (a.onOpen l).graded f.dr
    (fun ι hi => f.rank_map (Classical.arbitrary P) ag epi ι hi)
  refine ⟨x,hx,t,?_⟩
  intro W hw hW hc hn u hu
  have ht : t.Onto W (a.horizontal l u) ((a.map f ag epi).horizontal l u)
      (fun p => f.dr.map (φ p)) := h W hw hW hc hn u hu
  refine ⟨ht, fun hX hZ => ?_⟩
  erw [a.read_all l u, (a.map f ag epi).read_all l u]
  exact ht.period (fun p => (X p).P) (fun p => (Z p).P) hX hZ (fun p _ => (ag p).P)

theorem Plan.inverse_bound (a : Plan φ j Z G) (f : Arrow R i j) (ag : f.agrees φ X Z)
    (mono : Function.Injective f.betti.mulVec) (l : a.Charts) :
    a.uniformly l (a.atInverse f ag mono l) := by
  obtain ⟨x,hx,t,h⟩ := (a.onOpen l).dual.graded f.dr.transpose
    (fun ι hi => f.rank_comap (Classical.arbitrary P) ag mono ι hi)
  refine ⟨x,hx,t.neg,?_⟩
  intro W hw hW hc hn u hu
  have ht : t.neg.Into W (a.horizontal l u) ((a.comap f ag mono).horizontal l u)
      (fun p => f.dr.map (φ p)) := by
    apply MinorData.Onto.into
    change t.Onto W _ (fun p z => dualF (ModuleFlag.comap (f.dr.map (φ p)) (a.horizontal l u p z))) _
    simp only [dualF_comap]
    exact h W hw hW hc hn u hu
  refine ⟨ht, fun hZ hX => ?_⟩
  erw [a.read_all l u, (a.comap f ag mono).read_all l u]
  exact ht.period (fun p => (Z p).P) (fun p => (X p).P) hZ hX (fun p _ => (ag p).P)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
