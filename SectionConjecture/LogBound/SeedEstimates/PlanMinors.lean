import SectionConjecture.LogBound.SeedEstimates.VertexMinor

/-!
# A single open for all intermediate estimates

Addendum, Proposition `prop:moving` (M3). Each occurrence has its own
numbering and grading. Each map also retains a splitting minor, including
its order of vanishing. The entire list is fixed before the compact window
and can be used on both families of returns together.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open NodeFrame
open scoped LaurentSeries

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {n : FI} {B : P → PointComparison n}
    {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

/-- The fixed data, indexed by occurrences in the plan. -/
def Plan.Orders (d : Plan φ n B Y) : Type := by
  induction d with
  | fuel s => exact Grading s.n
  | @plus i j _ _ _ _ _ _ p q => exact Grading (FI.of (i.α ⊕ j.α)) × p × q
  | @map i j _ _ _ _ _ _ _ p => exact Grading j × MinorData i j × p
  | @comap i j _ _ _ _ _ _ _ p => exact Grading i × MinorData j i × p

/-- All the vertex equations and graded lower bounds hold for the same
actual evaluations. The Betti versions use period bounds at the two
adjacent vertices, with the same indices as the de Rham bounds. -/
def Plan.estimates (d : Plan φ n B Y) : d.Charts → d.Orders → d.Curves → Set P → Prop := by
  induction d with
  | fuel s => exact (Plan.fuel (φ := φ) s).atVertex
  | plus a b p q =>
    exact fun l t u W =>
      (a.plus b).atVertex l t.1 u W ∧
        p l.1 t.2.1 u.1 W ∧ q l.2 t.2.2 u.2 W
  | map a f ag epi p =>
    exact fun l t u W =>
      (a.map f ag epi).atVertex l t.1 u W ∧
        a.atImage f ag epi l t.2.1 u W ∧ p l t.2.2 u W
  | comap a f ag mono p =>
    exact fun l t u W =>
      (a.comap f ag mono).atVertex l t.1 u W ∧
        a.atInverse f ag mono l t.2.1 u W ∧ p l t.2.2 u W

omit [Tangent.Current] in
private theorem avoid_three {x y z : R} {W : Set P}
    (h : ∀ p ∈ W, φ p (x * (y * z)) ≠ 0) :
    (∀ p ∈ W, φ p x ≠ 0) ∧ (∀ p ∈ W, φ p y ≠ 0) ∧ ∀ p ∈ W, φ p z ≠ 0 := by
  have ht (p : P) (hp : p ∈ W) : φ p x ≠ 0 ∧ φ p y ≠ 0 ∧ φ p z ≠ 0 := by
    simpa only [map_mul, ne_eq, mul_eq_zero, not_or] using h p hp
  exact ⟨fun p hp => (ht p hp).1, fun p hp => (ht p hp).2.1, fun p hp => (ht p hp).2.2⟩

theorem Plan.all_estimates [IsDomain R] [TopologicalSpace P] [Nonempty P]
    (d : Plan φ n B Y) (l : d.Charts) : d.uniformly l (d.estimates l) := by
  induction d with
  | fuel s => exact (Plan.fuel (φ := φ) s).vertex_bound l
  | plus a b ha hb =>
    obtain ⟨x,hx,g,hg⟩ := (a.plus b).vertex_bound l
    change a.Charts × b.Charts at l
    obtain ⟨y,hy,s,hs⟩ := ha l.1
    obtain ⟨z,hz,t,ht⟩ := hb l.2
    refine ⟨x * (y * z), mul_ne_zero hx (mul_ne_zero hy hz), (g,s,t), ?_⟩
    intro W hw hW hc hn u hu
    obtain ⟨nx,ny,nz⟩ := avoid_three hn
    change a.Curves × b.Curves at u
    change a.covered l.1 u.1 W ∧ b.covered l.2 u.2 W at hu
    exact ⟨hg W hw hW hc nx u hu, hs W hw hW hc ny u.1 hu.1, ht W hw hW hc nz u.2 hu.2⟩
  | map a f ag epi ha =>
    obtain ⟨x,hx,g,hg⟩ := (a.map f ag epi).vertex_bound l
    obtain ⟨y,hy,s,hs⟩ := a.image_bound f ag epi l
    obtain ⟨z,hz,t,ht⟩ := ha l
    refine ⟨x * (y * z), mul_ne_zero hx (mul_ne_zero hy hz), (g,s,t), ?_⟩
    intro W hw hW hc hn u hu
    obtain ⟨nx,ny,nz⟩ := avoid_three hn
    exact ⟨hg W hw hW hc nx u hu, hs W hw hW hc ny u hu, ht W hw hW hc nz u hu⟩
  | comap a f ag mono ha =>
    obtain ⟨x,hx,g,hg⟩ := (a.comap f ag mono).vertex_bound l
    obtain ⟨y,hy,s,hs⟩ := a.inverse_bound f ag mono l
    obtain ⟨z,hz,t,ht⟩ := ha l
    refine ⟨x * (y * z), mul_ne_zero hx (mul_ne_zero hy hz), (g,s,t), ?_⟩
    intro W hw hW hc hn u hu
    obtain ⟨nx,ny,nz⟩ := avoid_three hn
    exact ⟨hg W hw hW hc nx u hu, hs W hw hW hc ny u hu, ht W hw hW hc nz u hu⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
