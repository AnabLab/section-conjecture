import SectionConjecture.LogBound.MarkedCatalogue.CommonBudget
import SectionConjecture.LogBound.Output.Price

/-!
# One catalogue entry at all its strikes

Lemmas 22.1–2, (22.3), §23.8, trchoice 351–360. The unsigned
row and its gates precede the choice of a strike. A bound on the
leaf shifts and the two fills makes the same block work throughout
the mesh. The restoration factor counts windows and row blocks.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot
open scoped Classical
open PriceRows FullRows CostedLists PriceBounds

namespace MarkedCatalogue

/-- Normalization shared by the observations of one comparison.
The allowance is in the units of the restored increment. -/
def normalization (A W : ℝ) : ℝ := max 1 (5 * W / A)

theorem one_normalization (A W : ℝ) : 1 ≤ normalization A W := le_max_left _ _

theorem fee {A : ℝ} (hA : 0 < A) (W : ℝ) : 5 * W ≤ A * normalization A W := by
  rw [mul_comm A]
  exact (div_le_iff₀ hA).mp (le_max_right 1 (5 * W / A))

/-- A bound for the window count gives one envelope constant for
the entire interval of exponents, independent of the cloud size. -/
theorem normalization_le {κ σ A W L : ℝ} {env : Envelope} (hk : 1 ≤ κ) (hs : σ ≤ 1)
    (hA : 0 < A) (hW : W ≤ L * (κ / κ ^ σ) ^ 2) (hF : 5 * L ≤ A * env.F) :
    normalization A W ≤ env.F * (κ / κ ^ σ) ^ 2 := by
  have hp := zero_lt_one.trans_le hk
  have hr : 1 ≤ κ / κ ^ σ := (one_le_div (Real.rpow_pos_of_pos hp σ)).mpr
    ((Real.rpow_le_rpow_of_exponent_le hk hs).trans_eq (Real.rpow_one _))
  apply max_le (one_le_mul_of_one_le_of_one_le env.one (one_le_pow₀ hr))
  rw [div_le_iff₀ hA]
  calc
    5 * W ≤ 5 * (L * (κ / κ ^ σ) ^ 2) := by gcongr
    _ = 5 * L * (κ / κ ^ σ) ^ 2 := (mul_assoc ..).symm
    _ ≤ A * env.F * (κ / κ ^ σ) ^ 2 := mul_le_mul_of_nonneg_right hF (sq_nonneg _)
    _ = _ := by ring

/-- At the actual program price there is no factor for the number
of lifts, markings or repetitions used to give a common length. -/
theorem weight_normalization_le {κ σ A L m : ℝ} {env : Envelope}
    {α : Type} (u v : Term α) (hk : 1 ≤ κ) (hs : σ ≤ 1)
    (hA : 0 < A) (hm : m ≤ L * (κ / κ ^ σ) ^ 2)
    (hF : 5 * Output.Family.weight u v L ≤ A * env.F) :
    normalization A (Output.Family.weight u v m) ≤ env.F * (κ / κ ^ σ) ^ 2 := by
  refine normalization_le hk hs hA ?_ hF
  unfold Output.Family.weight
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end MarkedCatalogue

open MarkedCatalogue

namespace FullRows.RowData

variable {L K : Type} [Fintype L] [Field K] [NumberField K] {e : L → ℕ+}

/-- The unsigned gate estimates, with the mesh cutoff reserved in
the score bound for the second operand and its fill. -/
structure AtMesh (r : RowData L K) (d : Level) (N M : ℝ)
    (s : GrowthBudget K e) (R : ℕ) : Prop where
  point : ∀ i, s.Carries (r.point i)
  left : s.Carries r.L₁
  right : s.Carries r.L₂
  cols : (Fintype.card (Cols r.u r.v) : ℝ) + 2 ≤ N
  flags : (r.Y.card : ℝ) ≤ N
  rad : r.M.rad ≤ (d.lam * d.k) * N
  flag_rad : ∀ y ∈ r.Y, |y| ≤ (d.lam * d.k) * N
  dim : d.lam ^ 2 * Real.log (Fintype.card r.M.port) ≤ (d.R / d.k) ^ 2 * N
  first : ∀ l, |((Branch.compile r.u).label l).2| ≤ d.R * (N - M)
  second : ∀ l, |((Branch.compile r.v).label l).2| ≤ d.R * (N - M)
  fill₁ : |r.C₁| ≤ d.R * (N - M)
  fill₂ : |r.C₂| ≤ d.R * (N - M)
  rows : Fintype.card (Rows r.u r.v) ≤ R

variable {d : Level} {N M : ℝ} {S : L → ℝ} {s : GrowthBudget K e} {R : ℕ}
  {r : RowData L K}

theorem AtMesh.bounded (g : r.AtMesh d N M s R) (hN : 1 ≤ N) (hd : ∀ j, 0 < S j)
    (hp : d.lam * (5 * s.pit S) ≤ d.R * N) {x : ℝ} (hx : |x| ≤ M) (ε : Bool) :
    (r.mark ε (d.R * x)).Bounded d N S s (rowScalarBudget K e r.u r.v) R := by
  refine marked_bounded g.point g.left g.right hN g.cols g.flags g.rad g.flag_rad g.dim
    (fun c => ?_) hd hp g.rows
  refine (abs_canonicalScore_le g.first g.second g.fill₁ g.fill₂ _).trans ?_
  rw [abs_mul, abs_of_pos d.R_pos]
  nlinarith only [mul_le_mul_of_nonneg_left hx d.R_pos.le]

end FullRows.RowData

namespace SignedSamples

/-- One set of gates at a label, with estimates uniform over the mesh.
The rational coefficients are taken directly from the two terms. -/
structure GateBlock {κ : ℝ} (hk : 2 ≤ κ) (b j h o : ℕ) (M : ℝ) where
  L : Type
  [fintype : Fintype L]
  K : Type
  [field : Field K]
  [number : NumberField K]
  e : L → ℕ+
  ι : K →+* qbar
  S : L → ℝ
  N : ℝ
  one : 1 ≤ N
  s : GrowthBudget K e
  R : ℕ
  pos : 0 < h
  depth : ∀ i, 0 < S i
  pit : (units hk b j).lam * (5 * s.pit S) ≤ (units hk b j).R * N
  rows : Fin h → RowData L K
  bound : ∀ i, (rows i).AtMesh (units hk b j) N M s R
  slot : L ↪ Fin o
  wind : L → ℕ+
  shift : L → Circle

namespace GateBlock

attribute [local instance] fintype field number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j h o : ℕ} {M x : ℝ} (g : GateBlock hk b j h o M)

/-- Both signs of the actual marked block, with the correct threshold,
positions and normalization. -/
def marked (A W : ℝ) (hx : |x| ≤ M) :
    MarkedRows hk b j h ((units hk b j).R * x) o :=
  MarkedRows.ofRows g.e g.ι g.S g.N (normalization A W) (one_normalization A W) g.s g.R
    g.pos g.rows (fun i => (g.bound i).bounded g.one g.depth g.pit hx false)
    g.slot g.wind g.shift

/-- The scalar budget is independent of the sign and strike. -/
theorem scalar (A W : ℝ) (hx : |x| ≤ M) :
    (g.marked A W hx).t = rowsScalarBudget g.e g.rows := rfl

end GateBlock
end SignedSamples
end
end SectionConjecture.LogBound
