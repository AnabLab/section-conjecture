import SectionConjecture.LogBound.WireTensor.Track
import SectionConjecture.LogBound.WireTensor.Action

/-!
# A generator for the join at a prescribed strike

For the switches between products of templates in [S]
(`prop:cloud-templates`, lines 4849–4859), each alternative is a
generator. The literal actions of the two inputs into their join
include the shift on the second input.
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

namespace Source

variable (p q : Source W R) (s : ℝ)

/-- The tagged sum has no conditioning rows, including after the shift. -/
theorem empty (i : ι) : IsEmpty (((q.rep.shift s).merge p.rep 1).pp i).K := by
  change IsEmpty (Σ b, (PP.sides ((q.rep.shift s).pp i) (p.rep.pp i) b).K)
  constructor
  rintro ⟨_ | _, e⟩ <;> exact Empty.elim e

/-- Keep a single generator for the shifted join. -/
def join : Source W R := rows ((q.rep.shift s).merge p.rep 1)

variable [ValuedLatticeLaws]

/-- The tagged generator gives the desired supremum. -/
theorem join_lat :
    (p.join q s).rep.lat = shift q.rep.lat s ⊔ p.rep.lat := by
  rw [join, ← eq_track (rows_track (empty p q s)), ValuedPresentation.merge_lat,
    ValuedLattice.merge_one, ValuedPresentation.shift_lat]

/-- The unshifted input embeds with identity map on the hub. -/
theorem first : p.rep.Lit (p.join q s).rep 1 :=
  (ValuedPresentation.lit_merge_right (q.rep.shift s) p.rep 1).post
    (lit_track (rows_track (empty p q s)))

/-- The other input embeds by the literal dilation. -/
theorem second :
    q.rep.Lit (p.join q s).rep (fun i => dilationₚ (W.t i) s (R i)) := by
  have h := (ValuedPresentation.lit_merge_left (q.rep.shift s) p.rep 1).post
    (lit_track (rows_track (empty p q s)))
  unfold ValuedPresentation.shift at h
  apply (ValuedPresentation.push_lit.mp h).congr
  exact .of_forall (fun i => Matrix.one_mul _)

end Source

namespace Source

variable [ValuedLatticeLaws] (p p' : Source W R) (q q' : Source W S)

omit [ValuedLatticeLaws] in
/-- The two pointwise dilations tensor to the dilation by the sum. -/
theorem dilation (s t : ℝ) (i : ι) :
    dilationₚ (W.t i) s (R i) ⊗ₖ dilationₚ (W.t i) t (S i) =
      dilationₚ (W.t i) (s + t) ((R.prod S) i) := by
  simp only [dilationₚ, smul_kronecker, kronecker_smul, one_kronecker_one, smul_smul,
    add_div, HasFullValueGroup.exp_add]
  rw [mul_comm (HasFullValueGroup.exp (t / W.t i))]

/-- The shifted tensor input fits in the product of the joins. -/
theorem shifted_le (s t : ℝ) :
    shift (p'.prod q').rep.lat (s + t) ≤
      ((p.join p' s).prod (q.join q' t)).rep.lat := by
  rw [← ValuedPresentation.shift_lat]
  apply ValuedPresentation.Lit.lat_le
  unfold ValuedPresentation.shift
  apply ValuedPresentation.push_lit.mpr
  apply (tensor (p.second p' s) (q.second q' t)).congr
  exact .of_forall fun i =>
    (dilation (W := W) (R := R) (S := S) s t i).trans (Matrix.one_mul _).symm

/-- A two-branch switch on the product is dominated by the product
of the two switches. -/
theorem join_le (s t : ℝ) :
    shift (p'.prod q').rep.lat (s + t) ⊔ (p.prod q).rep.lat ≤
      ((p.join p' s).prod (q.join q' t)).rep.lat :=
  sup_le (shifted_le p p' q q' s t) (tensor_le (p.first p' s) (q.first q' t))

end Source

end
end SectionConjecture.LogBound.WireTensor
