import SectionConjecture.LogBound.Output.Transfer
import SectionConjecture.LogBound.Pivot.Series

/-!
# A common family of two-output registers

Lemma 22.2 (`lem:pivot`). Uniform control of cloud sites gives the
radius bounds. Every expression is fixed before taking the limit.
-/

open Matrix

namespace SectionConjecture.LogBound.Output

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Scored
open scoped Classical

open Pivot Stack Stack.Window Schanuel.Pairing

variable {ι α : Type} {W : Env ι} {R : Reg ι} {u v : Term α}

/-- The largest absolute site of the wire bank. -/
def radius {X : Type} [Fintype X] (B : Bank X) : ℝ :=
  B.sites.sup' ⟨B.anchor.val, B.anchor.property⟩ abs

private theorem radial {X : Type} [Fintype X] (B : Bank X) (n : PortLayout)
    (h : n.net.supp ⊆ (B.sites : Set ℝ)) : n.rad ≤ radius B := by
  rw [PortLayout.rad_le_iff]
  intro y hy
  rcases (n.mem_sites y).mp hy with rfl | hy
  · rw [abs_zero]
    exact (abs_nonneg B.anchor.val).trans (Finset.le_sup' abs B.anchor.property)
  · exact Finset.le_sup' abs (h hy)

/-- A nonempty register pair. The volume is normalized by both outputs. -/
abbrev pair (R : Reg ι) : Reg ι := (Reg.const ι Bool).prod R

/-- A fixed pair of expressions throughout the cloud, with all leaf
gates, fill projections, scores and port layouts allowed to vary by index. -/
structure Family (W : Env ι) (R : Reg ι) (u v : Term α) where
  bank : ∀ i, Bank (R i)
  T : ∀ i, Window (bank i) (W.t i) (Branch.compile u) (Branch.compile v)
  mild : W.Mild (fun i => radius (bank i) / W.eps i)

namespace Family

variable (S : Family W R u v)

private theorem dim (W : Env ι) (R : Reg ι) :
    W.Mild (fun i => R.dim i / (pair R).bulk i) := by
  apply (W.mild_const 1).of_le
  intro i
  apply (div_le_one ((pair R).dim_pos i)).mpr
  change R.dim i ≤ ((Presentation.Frame.const ι Bool).prod R.toFrame).dim i
  rw [Presentation.Frame.dim_prod]
  change R.dim i ≤ (Fintype.card Bool : ℝ) * R.dim i
  rw [Fintype.card_bool, Nat.cast_ofNat]
  linarith [(R.dim_pos i)]

private theorem original_rad :
    W.Mild (fun i => (S.bank i).W.gen.portLayout.rad / W.eps i) :=
  S.mild.of_le fun i => div_le_div_of_nonneg_right
    (radial _ _ (S.bank i).cover) (W.eps_pos i).le

/-- Both operand terms have the same sources at the normalization of the pair. -/
def series : Pivot.Series α W (pair R).bulk R where
  ports i := (S.bank i).W.gen.portLayout
  g i := (S.T i).sources
  size := dim W R
  rad := S.original_rad

/-- The unshifted wire product, prior to each of the two fill shifts. -/
def wires : Rep W (pair R).bulk R :=
  Rep.ofGen (W := W) (d := (pair R).bulk) R.toFrame (fun i => (S.bank i).W.gen)
    (dim W R) S.original_rad

/-- Apply the corresponding baseline shift at the original scale. -/
def base (b : Bool) : Rep W (pair R).bulk R :=
  S.wires.push R.toFrame _ (fun i => Surj.dilation (W.t i) ((S.T i).floor b) (R i))

/-- The exact baseline presentation used in the independent image. -/
theorem base_pp (b : Bool) (i : ι) : (S.base b).pp i = baseline (S.T i) b := rfl

variable (L : ∀ i, Bool → (Matrix (R i) (R i) ℂ)ˣ) (Z : ∀ i, Matrix (R i) (R i) ℂ)

private theorem compact_size (i : ι) :
    ((S.T i).full (L i) (Z i)).size =
      (Fintype.card (Rows (Branch.compile u) (Branch.compile v)) : ℝ) * R.dim i := by
  let A := Branch.compile u
  let C := Branch.compile v
  change (Fintype.card ((A.E ⊕ C.E) × R i ⊕ Bool × R i) : ℝ) =
    (Fintype.card (Rows A C) : ℝ) * Fintype.card (R i)
  rw [Fintype.card_congr (order (index A C) (R i)), Fintype.card_prod, Nat.cast_mul]

/-- The actual scored stack at every index, normalized by the two outputs.
Its radius bound and its size bound are derived from the original data. -/
def stacked : Rep W (pair R).bulk (pair R) where
  pp i := (S.T i).full (L i) (Z i)
  size := by
    simp only [compact_size, mul_div_assoc]
    exact (dim W R).const_mul (Nat.cast_nonneg _)
  rad := by
    refine S.mild.of_le fun i => div_le_div_of_nonneg_right ?_ (W.eps_pos i).le
    exact radial (S.bank i) _ ((S.bank i).support
      (J := Cols (Branch.compile u) (Branch.compile v)))

/-- The genuine direct sum followed by the operation with the four images. -/
def independent : Rep W (pair R).bulk (pair R) :=
  let p := (S.series.nested u).sum (S.series.nested v)
  let q := (S.base false).sum (S.base true)
  (p.sum q).push (pair R).toFrame (fun i => direct (S.T i) (L i) (Z i))
    (fun i => onto (S.T i) (L i) (Z i))

/-- Unfold to the two displayed terms with their respective leaf assignments. -/
theorem independent_pp (i : ι) :
    (S.independent L Z).pp i =
      separate (S.T i) (L i) (Z i)
        (Display.ofTerm (S.T i).sources (W.t i) u)
        (Display.ofTerm (S.T i).sources (W.t i) v) := by
  unfold independent
  dsimp only
  rw [Rep.push_pp, Rep.sum_pp, Rep.sum_pp, Rep.sum_pp, Pivot.Series.nested_pp,
    Pivot.Series.nested_pp, base_pp, base_pp]
  rfl

/-- The full scored model and the direct geometric operation have the
same value in [S]'s lattice. No hypothesis on the difference of volumes. -/
theorem lattice [Presentation.Sound] :
    (S.stacked L Z).lat = (S.independent L Z).lat := by
  refine equal (J := Cols (Branch.compile u) (Branch.compile v)) (.of_forall fun i => ?_)
  rw [independent_pp]
  let D := Display.ofTerm (S.T i).sources (W.t i) u
  let E := Display.ofTerm (S.T i).sources (W.t i) v
  let p := compact (S.T i) (L i) (Z i)
  let q := tagged (S.T i) (L i) (Z i) D E
  exact ⟨p.maps q (W.t_pos i), q.maps p (W.t_pos i)⟩

end Family

end
end SectionConjecture.LogBound.Output
