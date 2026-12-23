import SectionConjecture.LogBound.Taps.Sum

/-!
# Fixed readings in the valued lattice

Lemmas 21.4 and 21.5 (`lem:permfix`, `lem:fixD`). The sum
estimates give two literal arrows, one for each direction. The
inverse law then fixes the lattice itself, including any volume
shift. The two expansions need not have the same number of terms.
-/

open Matrix

namespace SectionConjecture.LogBound.Taps

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open Schanuel.ShiftedLattice Filter
open scoped Classical Kronecker ValuedScan

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι}
  {Γ Δ R : Reg ι}

/-- Polynomial growth in the cloud parameter suffices. -/
theorem mild_bits {C r : ℝ} (hr : 0 ≤ r)
    (h : ∀ᶠ i in W.U, (Fintype.card (Γ i) : ℝ) ≤ C * W.eps i ^ (-r)) :
    W.Mild (fun i => bits (Γ i)) := by
  have hlog : W.Mild (fun i => Real.log (Fintype.card (Γ i))) := by
    apply Pace.mild_log_of_poly (C := C) hr
    filter_upwards [h] with i hi
    exact ⟨by positivity, hi⟩
  simpa only [bits, Nat.card_eq_fintype_card, Real.logb, div_eq_inv_mul] using
    hlog.const_mul (show 0 ≤ (Real.log 2)⁻¹ by positivity)

/-- At almost every index the same presentation admits a tapped
description with the indicated expansion for the hub matrix. -/
def Admits (p : ValuedPresentation W d R.toFrame) (M : Mats R.toFrame R) (Γ : Reg ι) : Prop :=
  W.Mild (fun i => bits (Γ i)) ∧
    ∀ᶠ i in W.U, ∃ (m : PortLayout) (f : R i → m.port),
      p.pp i = (gen f).pp ∧ Expansion f (M i) (Γ i)

/-- One direction of the comparison. The width times the logarithm
of the number of terms is mild in units of the cloud scale. -/
theorem Admits.literal {p : ValuedPresentation W d R.toFrame} {M : Mats R.toFrame R}
    (h : Admits p M Γ) : p.Lit p M := by
  refine ⟨fun i => (2 * (p.pp i).portLayout.rad + W.t i) * bits (Γ i), ?_, ?_⟩
  · have base := (p.rad.const_mul (show (0 : ℝ) ≤ 2 by norm_num)).add W.mild_t
    simpa only [add_div, mul_div_right_comm _ (bits (Γ _)), mul_div_assoc,
      div_mul_eq_mul_div] using base.mul h.1 (fun _ => bits_nonneg _)
  · filter_upwards [h.2] with i hi
    obtain ⟨m, f, hp, hf⟩ := hi
    rw [hp]
    exact hf.witness (W.t_pos i)

variable [ValuedLatticeLaws] {p : ValuedPresentation W R.bulk R.toFrame}
  {r : ValuedOriginComponent W R} {D : ValuedAction.Gate W R}

/-- Lemma 21.4. Both arrows use the same unshifted lattice. -/
theorem fixed (hf : Admits p D.mat Γ) (hb : Admits p D.inverse.mat Δ)
    {a : ℝ} (hr : r.val = shift p.lat a) : D.act r = r := by
  apply Component.ext
  rw [D.value, hr, ValuedLattice.push_shift,
    ValuedLattice.push_eq_of_inverse D.right hf.literal.lat_arrow hb.literal.lat_arrow]

/-- Equation (21.5) for any of the reference flags with such taps. -/
theorem distance (hf : Admits p D.mat Γ) (hb : Admits p D.inverse.mat Δ)
    {a : ℝ} (hr : r.val = shift p.lat a) (x : ValuedOriginComponent W R) :
    dist (D.act x) r = dist x r := by
  simpa only [fixed hf hb hr] using D.dist_eq x r

end
end SectionConjecture.LogBound.Taps
