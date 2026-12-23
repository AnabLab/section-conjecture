import SectionConjecture.LogBound.ValuedOutput.Family
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.VolumeBounds

/-!
# Volume of a product of valued generators

The product argument in [S], Proposition `prop:cloud-templates`
(lines 4736–4763), as used in Lemma 21.4 (`lem:permfix`) and
§22.1. At native volume scale the finite-place law for generators
is exactly additive. This step uses only presentations without
conditioning equations.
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

/-- A family of generators with positions of mild scaled radius. -/
structure Source (W : ValuedEnvironment ι) (R : Reg ι) where
  g : ∀ i, Gen (R i)
  rad : W.Mild (fun i => (g i).portLayout.rad / W.eps i)

namespace Source

variable (p : Source W R) (q : Source W S)

/-- The presentation at native bulk, with no conditioning rows. -/
def rep : ValuedPresentation W R.bulk R.toFrame :=
  ValuedPresentation.ofGen R.toFrame p.g
    (by simpa only [Reg.bulk, div_self (R.dim_pos _).ne'] using W.mild_const 1) p.rad

/-- Tensor the two generators before passing to the lattice. -/
def prod : Source W (R.prod S) where
  g i := (p.g i).prod (q.g i)
  rad := (p.rad.max q.rad).of_le fun i => by
    rw [max_div_div_right (W.eps_pos i).le]
    exact div_le_div_of_nonneg_right (PortLayout.rad_prod_le ..) (W.eps_pos i).le

variable [ValuedLatticeLaws]

/-- The volume in the lattice is the trimmed family of the
finite generator volumes. -/
theorem volume :
    vol p.rep.lat = trim W.U (fun i => (p.g i).volₚ (W.bell i)) := by
  rw [vol_floor_latₚ]
  refine congrArg (trim W.U) (funext fun i => ?_)
  change (p.g i).pp.volₚ _ = _
  rw [PP.volₚ, ValuedVolumeLaws.pp, Gen.vol_eqₚ]

/-- Exact additivity at the natural bulk of the product register. -/
theorem volume_prod : vol (p.prod q).rep.lat = vol p.rep.lat + vol q.rep.lat := by
  rw [volume, volume, volume, ← trim_add]
  exact congrArg (trim W.U) (funext fun i => Gen.vol_prodₚ (p.g i) (q.g i) _)

end Source

end
end SectionConjecture.LogBound.WireTensor
