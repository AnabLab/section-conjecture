import SectionConjecture.LogBound.TapTemplates.Labels
import SectionConjecture.LogBound.Taps.Fixed

/-!
# Matching taps with different ambient ports

Section 16, [S, cloud-templates]. The local map between
columns is defined on the whole port. Equality on the rows
is enough to transport every solution with cost zero.
-/

namespace SectionConjecture.LogBound.TapTemplates

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice
open Matrix Filter
open scoped Classical Kronecker

variable {X Y : Type}

open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
  {Z : Frame ι} {d : Bulk ι}


/-- One direction of the comparison, before any limit. -/
theorem arrow [Fintype X] [DecidableEq X] {g h : Gen X} {R : Tests X}
    (hg : Reads g R) (hh : Reads h R) (t : ℝ) :
    ∃ E, ValuedColumnCost t g.pp.portLayout h.pp.portLayout E 0 ∧
      g.pp.Action h.pp 1 E := by
  obtain ⟨f, hf, ht⟩ := hg
  obtain ⟨q, hq, hy⟩ := hh
  obtain ⟨p,hp,he⟩ := extension (f := q) (q := f)
    (L := h.portLayout.net) (M := g.portLayout.net)
    (fun u x y e => (ht u x y).mpr ((hy u x y).mp e))
  refine ⟨_, ValuedColumnCost.probe t hp, ?_⟩
  intro v x hx
  rw [PP.sol_pp, hf] at hx
  rw [PP.sol_pp, hq, one_mulVec, ← hx, probe_mulVec, probe_mulVec, probe_mulVec]
  funext i
  exact congrArg v (he i)

/-- Allow an arbitrary presentation of each probe. -/
def Represents (p : ValuedPresentation W d Z) (R : ∀ i, Tests (Z i)) : Prop :=
  ∀ i, ∃ g : Gen (Z i), p.pp i = g.pp ∧ Reads g (R i)

variable {p q : ValuedPresentation W d Z} {R : ∀ i, Tests (Z i)}

/-- The cost of the change is zero at every index. -/
theorem Represents.lit (hp : Represents p R) (hq : Represents q R) : p.Lit q 1 := by
  apply ValuedPresentation.lit_of_cost_zero
  intro i
  obtain ⟨g,eg,hg⟩ := hp i
  obtain ⟨f,ef,hf⟩ := hq i
  rw [eg,ef]
  exact arrow hg hf _

/-- In particular the volume correction is the same. -/
theorem Represents.same [ValuedLatticeLaws] (hp : Represents p R)
    (hq : Represents q R) : p.lat = q.lat :=
  le_antisymm (hp.lit hq).lat_le (hq.lit hp).lat_le

end
end SectionConjecture.LogBound.TapTemplates
