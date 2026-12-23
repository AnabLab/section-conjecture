import SectionConjecture.LogBound.WireTensor.Generators
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Reindexing

/-!
# Transport solutions and remove empty conditioning registers

[S], Proposition `prop:cloud-templates`, and Lemma 21.4
(`lem:permfix`). The valued version of the tracking argument in
[S] uses an integral probe. In particular a tagged sum of two plain
generators can again be treated as a single generator.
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

variable {A B : ValuedPresentation W R.bulk R.toFrame}

/-- Relabelling the cloud locally, with no change at the hub, costs zero. -/
theorem lit_track (h : ∀ i, (A.pp i).Track (B.pp i) (.refl _)) : A.Lit B 1 := by
  apply ValuedPresentation.lit_of_cost_zero
  intro i
  obtain ⟨e, he, hsol⟩ := h i
  refine ⟨_, ValuedColumnCost.probe (W.t i) he.symm, ?_⟩
  intro v x hv
  change (B.pp i).Sol (probe e.symm *ᵥ v) ((1 : Matrix (R i) (R i) ℂ) *ᵥ x)
  rw [probe_mulVec, one_mulVec]
  exact (hsol v x).mp hv

/-- Both directions of the same change of ports. -/
theorem eq_track [ValuedLatticeLaws] (h : ∀ i, (A.pp i).Track (B.pp i) (.refl _)) :
    A.lat = B.lat :=
  le_antisymm (lit_track h).lat_le (lit_track (fun i => (h i).symm)).lat_le

namespace Source

/-- Keep just the output rows. This is used when the omitted set is empty. -/
def rows (A : ValuedPresentation W R.bulk R.toFrame) : Source W R where
  g i := (A.pp i).gen.rows _ Sum.inr_injective
  rad := A.rad

/-- An empty space of conditioning equations can be erased. -/
theorem rows_track (h : ∀ i, IsEmpty (A.pp i).K) (i : ι) :
    (A.pp i).Track ((rows A).rep.pp i) (.refl _) := by
  have := h i
  refine ⟨.refl _, fun _ _ _ => id, fun v x => ?_⟩
  refine Iff.trans ?_ (PP.sol_pp ((rows A).g i) v x).symm
  constructor
  · intro hv
    exact funext fun j => congrFun hv (.inr j)
  · intro hv
    ext (k | j)
    · exact isEmptyElim k
    · exact congrFun hv j

/-- The all-zero temperature register. -/
def origin (W : ValuedEnvironment ι) (R : Reg ι) : Source W R where
  g i := Gen.wire 0 (R i)
  rad := (W.mild_const 0).of_le fun i =>
    div_nonpos_of_nonpos_of_nonneg
      ((PortLayout.rad_atom_le ..).trans_eq abs_zero) (W.eps_pos i).le

/-- The origin is compatible with products at the level of lattices. -/
theorem prod_origin [ValuedLatticeLaws] (W : ValuedEnvironment ι) (R S : Reg ι) :
    ((origin W R).prod (origin W S)).rep.lat = originₚ W (R.prod S) := by
  apply eq_track
  intro i
  exact (PP.track_gens (Gen.wire 0 (R i)) (Gen.wire 0 (S i))).symm.trans (PP.track_wires 0)

end Source

end
end SectionConjecture.LogBound.WireTensor
