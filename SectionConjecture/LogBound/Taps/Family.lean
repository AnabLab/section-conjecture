import SectionConjecture.LogBound.Taps.Fixed
import SectionConjecture.LogBound.Taps.Partition

/-!
# A family of tapped readings

Lemma 21.4 (`lem:permfix`). Use the actual permutation
expansions on the hub and the base and quotient labels of each
flag. The radius comes from the temperatures alone. There is no
restriction on the sizes of the integral mode matrices.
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

variable [HasFullValueGroup]

/-- The decomposition in Lemma 21.4 at a single index. -/
def Flag.Decomposition {X Z : Type} [DecidableEq X] (F : Flag X)
    (A : Matrix (X × Z) (X × Z) ℂ) (Γ : Type) [Fintype Γ] : Prop :=
  ∃ (g : Γ → Equiv.Perm X) (B : Γ → Matrix Z Z ℂ),
    A = ∑ i, (g i).pmat ℂ ⊗ₖ B i ∧
    (∀ i, F.Preserves (g i)) ∧ ∀ i, EntrywiseNormBound (B i) 1

/-- The family of successive partitions, with a uniform bound on
the heights of the taps in units of the cloud scale. -/
structure Family {ι : Type} (W : ValuedEnvironment ι) (X : Reg ι) where
  flag : ∀ i, Flag (X i)
  bound : ι → ℝ
  mild : W.Mild (fun i => bound i / W.eps i)
  base : ∀ i, |(flag i).base| ≤ bound i
  site : ∀ i j, |(flag i).site j| ≤ bound i

namespace Family

variable {ι : Type} {W : ValuedEnvironment ι} {X Z Γ Δ : Reg ι} (F : Family W X)

/-- The unshifted tapped presentation, at its native bulk. -/
def tapped (Z : Reg ι) : ValuedPresentation W (X.prod Z).bulk (X.prod Z).toFrame :=
  ValuedPresentation.ofGen (X.prod Z).toFrame
    (fun i => gen ((F.flag i).label (Z i)))
    (by simpa only [Reg.bulk, div_self ((X.prod Z).dim_pos _).ne'] using W.mild_const 1)
    (F.mild.of_le fun i => by
      apply div_le_div_of_nonneg_right _ (W.eps_pos _).le
      apply (PortLayout.rad_prod_le _ _).trans
      refine max_le ((PortLayout.rad_atom_le ..).trans ?_) ((F.flag i).radius (F.base i) (F.site i))
      rw [abs_zero]
      exact (abs_nonneg _).trans (F.base i))

/-- An eventual expansion with a mild logarithm of its length. -/
def Decomposes (Z : Reg ι) (A : Mats (X.prod Z).toFrame (X.prod Z)) (Γ : Reg ι) : Prop :=
  W.Mild (fun i => bits (Γ i)) ∧
    ∀ᶠ i in W.U, (F.flag i).Decomposition (Z := Z i) (A i) (Γ i)

variable {F} {A : Mats (X.prod Z).toFrame (X.prod Z)}

/-- From the permutation formula to the local cloud actions. -/
theorem Decomposes.admits (h : F.Decomposes Z A Γ) : Admits (F.tapped Z) A Γ := by
  refine ⟨h.1, ?_⟩
  filter_upwards [h.2] with i hi
  obtain ⟨g, B, hA, hg, hb⟩ := hi
  refine ⟨_, (F.flag i).label (Z i), rfl, ?_⟩
  rw [hA]
  exact (F.flag i).expand g B hg hb

/-- Integral coefficients also give the scaled local bound for the
isometric action, independent of the number of summands. -/
theorem Decomposes.bound (h : F.Decomposes Z A Γ) :
    ∀ᶠ i in W.U, MatrixHeight.LocalBound (.fin valuationPlace) (0 / W.t i) (A i) := by
  filter_upwards [h.admits.2] with i hi
  obtain ⟨m, f, _, B, s, he, hb⟩ := hi
  have hm : EntrywiseNormBound (A i) 1 := by
    rw [he]
    exact .sum_same _ zero_le_one (fun j _ => (hb j).1)
  rw [zero_div]
  intro a b
  rw [Real.exp_zero]
  exact hm.2 a b

variable {U : ∀ i, (Matrix (X i × Z i) (X i × Z i) ℂ)ˣ}

/-- Construct the bounded gate directly from the two expansions. -/
def gate (hf : F.Decomposes Z (fun i => (U i).val) Γ)
    (hb : F.Decomposes Z (fun i => (U i).inv) Δ) : ValuedAction.Gate W (X.prod Z) where
  matrix := U
  bounds := ⟨0, hf.bound, hb.bound⟩

variable [ValuedLatticeLaws] {r : ValuedOriginComponent W (X.prod Z)} {a : ℝ}

/-- Lemma 21.4 (`lem:permfix`) for a reading given by its tapped
generator up to a shift. No separate operator bound is required. -/
theorem permfix (hf : F.Decomposes Z (fun i => (U i).val) Γ)
    (hb : F.Decomposes Z (fun i => (U i).inv) Δ)
    (hr : r.val = shift (F.tapped Z).lat a) : (gate hf hb).act r = r :=
  fixed hf.admits hb.admits hr

/-- Equation (21.5) (`eq:strip5`) for an already specified gate. -/
theorem strip {D : ValuedAction.Gate W (X.prod Z)} (hf : F.Decomposes Z D.mat Γ)
    (hb : F.Decomposes Z D.inverse.mat Δ) (hr : r.val = shift (F.tapped Z).lat a)
    (x : ValuedOriginComponent W (X.prod Z)) :
    dist (D.act x) r = dist x r :=
  distance hf.admits hb.admits hr x

end Family

end
end SectionConjecture.LogBound.Taps
