import SectionConjecture.LogBound.Numerical
import SectionConjecture.LogBound.Deletion

/-!
# The rank table and the numerical obstruction

This file spells out the implication in Theorem 17.4 from the geometric rank
bounds, the limiting cost of evaluation, and the combined five readings to the
numerical inequality. All charges are *totals* over the R jet orders. Only the
directions of the rank table actually used in the proof are assumed.
-/

namespace SectionConjecture.LogBound

open Request

/-- Groups and measurements of §§16–17. There are `s+1` digit intervals.
`m` measures restrictions on the first register in the common calculation.
The other fields are measured lengths, with all averaging already performed. -/
structure Readings (h d : ℕ) (α : Type) where
  m : α → ℝ
  s : ℕ
  U : ℕ → α
  D : ℕ → Request h d → α
  plus : α
  pc : α
  pcC : α
  allA : ℝ
  allB : ℝ
  topA : ℝ
  cx : ℝ
  c : ℝ
  cxo : ℝ
  arcG : ℝ
  arcCN : ℝ

namespace Readings

variable {h d R : ℕ} {α : Type} (a : Readings h d α)

/-- Sum of ordinary evaluation losses for a single request. -/
def loss (ν : Request h d) : ℝ :=
  ∑ j ∈ Finset.range (a.s+1), (a.m (a.U j) - a.m (a.D j ν))

/-- The length read by H in the arc calculation, after undoing the shear. -/
def H : ℝ := a.arcG + a.arcCN

/-- The flag F of §16, with its two distinct positive levels above U₁. -/
def F : ℝ :=
  (a.m a.plus + a.allB) + (a.m a.plus + a.cxo) +
    ∑ j ∈ Finset.range a.s, a.m (a.U (j+1))

/-- The four leading terms of V_ν and the remaining digit cuts. -/
def V (ν : Request h d) : ℝ :=
  (a.allA + a.allB) + (a.topA + a.allB) +
    (a.m a.plus + a.cx) + (a.m (a.D 0 ν) + a.c) +
    ∑ j ∈ Finset.range a.s, a.m (a.D (j+1) ν)

/-- The result of combining the five measurements, after conversion to lengths.
E and Λ contribute `allA` and `allB`, respectively. -/
def Combined (ε : ℝ) : Prop :=
  ∀ ν, a.H + a.F + a.allA + a.allB ≤ a.V ν + ε

theorem cancel (ν : Request h d) :
    a.H + a.F + a.allA + a.allB - a.V ν =
      a.loss ν + (a.m a.plus - a.m (a.U 0)) -
        (a.topA + a.cx + a.c - a.arcG - a.arcCN - a.cxo) := by
  unfold H F V loss
  rw [Finset.sum_range_succ', Finset.sum_sub_distrib]
  ring

/-- Conditions on the restrictions in the common calculation. No condition on
the factorization of a p-adic receiving point occurs here. -/
structure Restrictions [Lattice α] [OrderTop α] : Prop where
  length : Length a.m
  inter : a.U 0 ⊓ a.pcC ≤ a.pc
  join : a.U 0 ⊔ a.pcC ≤ a.plus
  sub : ∀ j < a.s+1, ∀ ν, a.D j ν ≤ a.U j
  cut : ∀ j < a.s+1,
    a.m (a.U j ⊓ Finset.univ.inf (a.D j)) ≤ a.m (a.U (j+1))

/-- Numerical parameters of Lemma 17.1 (`lem:table`). In the draft the last
three entries are respectively the sums of xᵢ, cᵢ, and i for 1 ≤ i ≤ R. -/
structure Charges where
  L : ℝ
  base : ℝ
  eqs : ℝ
  X : ℝ
  out : ℝ
  sumX : ℝ
  sumC : ℝ
  sumI : ℝ

/-- The quantity J from Lemma 14.3 (`lem:coefs`). -/
noncomputable def Charges.J (b : Charges) (h d : ℕ) (η : ℝ) : ℝ :=
  count h d * b.L - η * weight h d

/-- Used directions of the ten rows in Lemma 17.1 (`lem:table`). The only
bound on the jet deficit is the estimate in Lemma 12.2 (`lem:equations`). -/
structure Table (R : ℕ) (η : ℝ) (b : Charges) : Prop where
  jet : b.sumX - b.sumC ≤ (R : ℝ) ^ h
  PI : b.base + b.J h d η + b.eqs - 2 * η * b.sumX ≤ a.m (a.U 0)
  I : a.m (a.U (a.s+1)) ≤ b.base + b.eqs - 2 * η * b.sumC
  pc : a.m a.pc ≤ b.base + b.L - 2 * η * R
  pcC : b.base + 2 * b.L - 2 * η * R ≤ a.m a.pcC
  top : a.topA ≤ b.base + b.J h d η + b.eqs + 2 * b.X + b.L + b.out
  G : b.base + b.J h d η - b.L - 2 * (1 - η) * d + b.eqs + b.X -
    2 * η * (b.sumX - R) ≤ a.arcG
  CX : a.cx ≤ b.L + b.X - 2 * η * (b.sumX + b.sumI - R)
  C : a.c ≤ b.L - 2 * η * R
  CXO : b.L + b.X + b.out ≤ a.cxo
  CN : b.L + b.X - 2 * η * b.sumI ≤ a.arcCN

variable {a} {η ε : ℝ} {b : Charges}

theorem Table.six_rows (ht : a.Table R η b) :
    a.topA + a.cx + a.c - a.arcG - a.arcCN - a.cxo ≤
      2 * b.L + 2 * (1 - η) * d - 2 * η * R := by
  linarith only [ht.top, ht.CX, ht.C, ht.G, ht.CN, ht.CXO]

theorem Table.jet_loss (ht : a.Table R η b) (hη : 0 ≤ η) :
    b.J h d η - 2 * η * (R : ℝ) ^ h ≤ a.m (a.U 0) - a.m (a.U (a.s+1)) := by
  have hj := mul_le_mul_of_nonneg_left ht.jet (show 0 ≤ 2 * η by positivity)
  linarith only [ht.PI, ht.I, hj]

variable [Lattice α] [OrderTop α]

/-- Per-request upper bound after freeing the extra constant. -/
theorem loss_le (hr : a.Restrictions) (ht : a.Table R η b)
    (hc : a.Combined ε) (ν : Request h d) :
    a.loss ν ≤ b.L + 2 * (1 - η) * d - 2 * η * R + ε := by
  have hcst : a.m a.pc + b.L ≤ a.m a.pcC := by linarith only [ht.pc, ht.pcC]
  have hplus := hr.length.extra_constant hr.inter hr.join hcst
  linarith only [a.cancel ν, hc ν, ht.six_rows, hplus]

/-- Theorem 17.4 (`thm:short`), algebraic conclusion. It is essential that a
single `a` is used when summing over ν. -/
theorem obstruction (hr : a.Restrictions) (ht : a.Table R η b)
    (hc : a.Combined ε) (hη : 0 ≤ η) : Obstruction h d R η ε := by
  have hl : a.m (a.U 0) - a.m (a.U (a.s+1)) ≤ ∑ ν, a.loss ν :=
    hr.length.telescope a.U a.D hr.sub hr.cut
  have hu := Finset.sum_le_card_nsmul Finset.univ a.loss
    (b.L + 2 * (1 - η) * d - 2 * η * R + ε) (fun ν _ => loss_le hr ht hc ν)
  rw [Finset.card_univ, nsmul_eq_mul] at hu
  have he := (ht.jet_loss hη).trans (hl.trans hu)
  unfold Obstruction
  unfold Charges.J Request.count at *
  linarith only [he]

end Readings

end SectionConjecture.LogBound
