import SectionConjecture.LogBound.ValuedReading.Product
import SectionConjecture.LogBound.WireBound.Active
import SectionConjecture.LogBound.WireTensor.Distance

/-!
# Heated inputs to the valued scan

Lemma 22.1 (`lem:compile5`), using the wire templates of (21.4).
The origin and single-wire estimates apply to any finite product
built from passive and heated registers. The rate bound is needed
only on the heated registers.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedReading.Product

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel.Window (belt rack aisle)
open Filter ValuedAction WireTensor ValuedReading
open ValuedScan (cutAt scan)
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι α : Type} {W : ValuedEnvironment ι}
  {R X : Reg ι} {u v : Term α}

/-- The generators underlying a scored product. -/
def source (F : Product W R) : Source W R :=
  ⟨fun i => (F.wire i).gen, F.rad⟩

variable [ValuedLatticeLaws]

/-- No separate integrability test is needed for a wire of bounded rate. -/
theorem plays_active (hR : WireBound.BoundedRate W R) (a : ℝ) :
    (active W R a).Plays :=
  WireBound.active hR a

variable {F F' : Product W R} {G G' : Product W X}

/-- Membership of a tensor product at its native bulk. -/
theorem plays_prod (h : F.Plays) (k : G.Plays) : (F.prod G).Plays :=
  Source.same_origin (p := F.source) (q := G.source) h k

/-- Tensoring on the left by the same scored product is nonexpanding. -/
theorem dist_right (h : F.Plays) (k : G.Plays) (k' : G'.Plays) :
    dist ((F.prod G).point (plays_prod h k)) ((F.prod G').point (plays_prod h k')) ≤
      dist (G.point k) (G'.point k') :=
  Source.dist_right (p := F.source) (q := G.source) (q' := G'.source) h k k'

/-- Distance is bounded by the sum of the errors on the two registers. -/
theorem dist_prod (h : F.Plays) (h' : F'.Plays) (k : G.Plays) (k' : G'.Plays) :
    dist ((F.prod G).point (plays_prod h k)) ((F'.prod G').point (plays_prod h' k')) ≤
      dist (F.point h) (F'.point h') + dist (G.point k) (G'.point k') :=
  Source.dist_prod (p := F.source) (p' := F'.source) (q := G.source) (q' := G'.source) h h' k k'

/-- The repeated input with an unused register on the left. -/
def repeatOn (R : Reg ι) (k : G.Plays) : ValuedOriginComponent W (R.prod X) :=
  ((origin W R).prod G).point (plays_prod (plays_origin W R) k)

/-- A passive register preserves the distance bound at the new bulk. -/
theorem dist_repeatOn (R : Reg ι) (k : G.Plays) (k' : G'.Plays) :
    dist (repeatOn R k) (repeatOn R k') ≤ dist (G.point k) (G'.point k') :=
  dist_right (plays_origin W R) k k'

end
end SectionConjecture.LogBound.ValuedReading.Product
