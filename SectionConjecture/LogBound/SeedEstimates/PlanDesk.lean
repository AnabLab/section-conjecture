import SectionConjecture.LogBound.SeedEstimates.DetectorDesk

/-!
# Arithmetic systems at the intermediate vertices of the issued plan

Trmark 188–211 and 299–318. Use the same rational bases and integral
splittings as the measured turns. This gives the action on the whole
lattice before imposing a finite precision.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period
open scoped LaurentSeries

variable {H : Hall} {R : Type} [CommRing R] {φ : EmbeddingReturn H → R →+* ℂ}
    {i j : FI} {U : EmbeddingReturn H → PointComparison i} {V : EmbeddingReturn H → PointComparison j}

namespace Motion

variable {a : Arrow R i j} {g : GL i.α ℚ} {h : GL j.α ℚ}

/-- Image lattice in the quotient basis, with the chosen projection. -/
theorem OnDesk.image (s : Split a.betti g h) (split : s.C * s.D = 1)
    (e : a.agrees φ U V) (src : OnDesk U g) : OnDesk V h := by
  obtain ⟨X, hi, hx⟩ := src
  let d : RouteSection i.α j.α := ⟨s.C, s.D, split⟩
  obtain ⟨law, eq⟩ := d.compatible_of_projection X (fun q => read (frame h) ((V q).move 0)) (by
    intro q
    have u := s.turn e q 0
    rw [← hx q] at u
    exact u)
  have hit (q : EmbeddingReturn H) :
      q.move (d.system X law) = read (frame h) ((V q).move 0) := Units.ext (eq q)
  refine ⟨d.system X law, integral_of_returns _ ?_, hit⟩
  intro q
  rw [hit]
  obtain ⟨y, hy, _⟩ := quotient_turn split (s.turn e q 0)
    ((hi.up_trZ q.x q.y q.route).trans (hx q))
  exact ⟨y, hy⟩

/-- Intersection lattice in the subobject basis, with the chosen inclusion. -/
theorem OnDesk.preimage (s : Split a.betti g h) (split : s.D * s.C = 1)
    (e : a.agrees φ U V) (tgt : OnDesk V h) : OnDesk U g := by
  obtain ⟨X, hi, hx⟩ := tgt
  let d : RouteSection j.α i.α := ⟨s.D, s.C, split⟩
  obtain ⟨law, eq⟩ := d.compatible_of_inclusion X (fun q => read (frame g) ((U q).move 0)) (by
    intro q
    have u := s.turn e q 0
    rw [← hx q] at u
    exact u.symm)
  have hit (q : EmbeddingReturn H) :
      q.move (d.system X law) = read (frame g) ((U q).move 0) := Units.ext (eq q)
  refine ⟨d.system X law, integral_of_returns _ ?_, hit⟩
  intro q
  rw [hit]
  obtain ⟨y, hy, _⟩ := subobject_turn split (s.turn e q 0)
    ((hi.up_trZ q.x q.y q.route).trans (hx q))
  exact ⟨y, hy⟩

end Motion

open Motion
variable [Tangent.Current] {F : ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L⸨X⸩ i}

/-- This applies also at each subplan, with the restriction of the same
input table. The basis is exactly the one used by Plan.integralGraph. -/
theorem Plan.onDesk (p : Plan φ i U F) (inputs : ∀ s ∈ p.inputs, OnDesk s.shot 1) :
    OnDesk U (p.basis (fun _ => 1)) := by
  induction p with
  | fuel s => exact inputs s (List.mem_singleton_self _)
  | plus _ _ left right =>
    exact (left (fun s hs => inputs s (List.mem_append_left _ hs))).sum
      (right (fun s hs => inputs s (List.mem_append_right _ hs)))
  | map a f agree epi child =>
    let b := quotientBasis f.betti epi (a.basis (fun _ => 1))
    exact OnDesk.image b.2.val b.2.property agree (child inputs)
  | comap a f agree mono child =>
    let b := subobjectBasis f.betti mono (a.basis (fun _ => 1))
    exact OnDesk.preimage b.2.val b.2.property agree (child inputs)

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
