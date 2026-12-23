import SectionConjecture.LogBound.WireTensor.Tails

/-!
# Distances under a common tensor factor

The upper bound in [S], Proposition `prop:cloud-templates`, as
used in (21.4). A passive tensor factor does not increase distance.
In particular equivalent generator choices give exactly the same
point after tensoring.
-/

open Matrix

namespace SectionConjecture.LogBound.WireTensor

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.Analysis
open scoped Classical Kronecker

open Schanuel.ShiftedLattice Filter

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {R S : Reg ι}

open MeasureTheory

variable [ValuedLatticeLaws]

/-- Comparison of both directed calls bounds distance, including
when the registers differ. -/
theorem distance_of_calls {x y : ValuedOriginComponent W R}
    {a b : ValuedOriginComponent W S}
    (h : ∀ s, call a.val b.val s ≤ call x.val y.val s)
    (k : ∀ s, call b.val a.val s ≤ call y.val x.val s) :
    dist a b ≤ dist x y := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [Priced.dist_sq, Priced.dist_sq]
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  refine integral_mono ((integrable_call ..).add (integrable_call ..))
    ((integrable_call ..).add (integrable_call ..)) ?_
  intro s
  apply add_le_add
  · rw [← liftH_le (H := RealGerm W.U), Component.liftH_call, Component.liftH_call]
    exact h s
  · rw [← liftH_le (H := RealGerm W.U), Component.liftH_call, Component.liftH_call]
    exact k s

namespace Source

variable {p p' : Source W R} {q q' : Source W S}

/-- Regard a generator in the component as a metric point. -/
def point (p : Source W R) (h : Same (originₚ W R) p.rep.lat) : ValuedOriginComponent W R :=
  ⟨p.rep.lat, h⟩

-- Name the product instance explicitly because typeclass search
-- unfolds the register projection before it can recover the register.
variable [IsOrigin (originₚ W (R.prod S))]
  (hp : Same (originₚ W R) p.rep.lat) (hp' : Same (originₚ W R) p'.rep.lat)
  (hq : Same (originₚ W S) q.rep.lat) (hq' : Same (originₚ W S) q'.rep.lat)

/-- Contraction on the first factor. -/
theorem dist_left :
    dist ((p.prod q).point (same_origin hp hq)) ((p'.prod q).point (same_origin hp' hq)) ≤
      dist (p.point hp) (p'.point hp') :=
  distance_of_calls (call_left p p' q) (call_left p' p q)

/-- Contraction on the second factor. -/
theorem dist_right :
    dist ((p.prod q).point (same_origin hp hq)) ((p.prod q').point (same_origin hp hq')) ≤
      dist (q.point hq) (q'.point hq') :=
  distance_of_calls (call_right p q q') (call_right p q' q)

/-- Both factors may vary. -/
theorem dist_prod :
    dist ((p.prod q).point (same_origin hp hq)) ((p'.prod q').point (same_origin hp' hq')) ≤
      dist (p.point hp) (p'.point hp') + dist (q.point hq) (q'.point hq') :=
  (dist_triangle _ ((p'.prod q).point (same_origin hp' hq)) _).trans
    (add_le_add (dist_left hp hp' hq) (dist_right hp' hq hq'))

/-- Tensor products respect both choices of generator in the
origin component. -/
theorem prod_congr (h : p.rep.lat = p'.rep.lat) (k : q.rep.lat = q'.rep.lat)
    (a : Same (originₚ W R) p.rep.lat) (b : Same (originₚ W S) q.rep.lat) :
    (p.prod q).rep.lat = (p'.prod q').rep.lat := by
  have a' : Same (originₚ W R) p'.rep.lat := h ▸ a
  have b' : Same (originₚ W S) q'.rep.lat := k ▸ b
  have hm : p.point a = p'.point a' := Component.ext h
  have hn : q.point b = q'.point b' := Component.ext k
  have he := dist_prod a a' b b'
  rw [hm, hn, dist_self, dist_self, add_zero] at he
  exact congrArg Component.val (dist_le_zero.mp he)

end Source

end
end SectionConjecture.LogBound.WireTensor
