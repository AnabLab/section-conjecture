import SectionConjecture.LogBound.ValuedWindow.Price
import SectionConjecture.LogBound.Signed.Evaluation

/-!
# Match the two signed prices after unit specialization

Equation (22.2) and §23.7. At p both signs are evaluated at
the prescribed tuple of units. A real limit of the negative
program suffices, even if no separate estimate for the positive
evaluation is available.
-/

open Matrix

namespace SectionConjecture.LogBound.ValuedWindow

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis Filter Topology
open scoped Classical

open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Output (pair)
open Output.Family (weight)
open ValuedOutput Scored
open WindowPrice (Gates gate gate_surj weight_bump)

variable [HasFullValueGroup]

variable {ι α : Type} {W : ValuedEnvironment ι} {R : Reg ι} {u v : Term α}


open Volume

variable [ValuedLatticeLaws] {p r : ℝ} {n : ℕ} {U : Ultrafilter ℕ}
  {a : Fin n → Reading u v p} {z : ℕ → Terms n} {t : ℝ}

/-- Match both signs of each arithmetic row with a fixed reading.
The index may be relabelled, preserving its cloud filter. -/
def Samples (U : Ultrafilter ℕ) (a : Fin n → Reading u v p) (t : ℝ)
    (z : ℕ → Terms n) : Prop :=
  ∀ i, ∃ g : ℕ → (a i).ι, Tendsto g U (a i).W.U ∧
    ∀ᶠ j in U, (z j).plus i = (a i).plus t (g j) ∧ (z j).minus i = (a i).minus t (g j)

/-- Real limit of the weighted difference of the two actual rows. -/
theorem Samples.difference (h : Samples U a t z) (i : Fin n) :
    Tendsto (fun j => weight u v p * ((z j).plus i - (z j).minus i)) U.toFilter
      (𝓝 ((a i).increment t)) := by
  obtain ⟨g, hg, he⟩ := h i
  refine (((a i).difference t).comp hg).congr' ?_
  filter_upwards [he] with j hj
  simp only [Function.comp_apply, hj.1, hj.2]

/-- The limit of each actual positive row follows from that of the
corresponding internal row and the geometric calculation. -/
theorem Samples.limits (h : Samples U a t z) (hp : 0 < p)
    (hm : ∀ i, ∃ b : ℝ, Tendsto (fun j => (z j).minus i) U.toFilter (𝓝 b)) :
    ∃ y : Terms n, (∀ i, Tendsto (fun j => (z j).plus i) U.toFilter (𝓝 (y.plus i))) ∧
      (∀ i, Tendsto (fun j => (z j).minus i) U.toFilter (𝓝 (y.minus i))) := by
  choose b hb using hm
  refine ⟨⟨fun i => (a i).increment t / weight u v p + b i, b⟩, ?_, hb⟩
  intro i
  refine (((h.difference i).div_const (weight u v p)).add (hb i)).congr fun j => ?_
  rw [mul_div_cancel_left₀ _ (WindowPrice.weight_pos u v hp).ne', sub_add_cancel]

variable {l h d j : ℕ} [Fact l.Prime] {ok : ℕ → ℕ → Prop}
  {L : Hubs.Lists l h d U ok} {w : ∀ i ν, UnitGrid.Torus l (L.dim i ν)}
  {ν : Request h d} {k : Test} {b : ℕ → Signed.Block n}

/-- The receiver half of the two pivot conditions for one selected
tuple of units and the actual specialized positive row, including H. -/
theorem Samples.receiver (hn : 0 < n) (hr : 0 < r) (q : ℝ)
    (E : Signed.Evaluation L j w ν k b)
    (hs : Samples U a (r * q) E.actual) :
    E.finite.Pivots (operands a hn hr) (weight u v p) q := by
  intro i
  exact tendsto_nhds_unique (hs.difference i)
    (((E.fp i).sub (E.fm i)).const_mul (weight u v p))

end
end SectionConjecture.LogBound.ValuedWindow
