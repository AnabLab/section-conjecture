import SectionConjecture.LogBound.SeedEstimates.SheetError
import SectionConjecture.LogBound.SeedEstimates.LabelledLeaf

/-!
# The occupied columns on two representatives of the same grid

Use the assigned grade at each occurrence. Count each occurrence with
multiplicity in the page bound. The number of other grades and the
number of possible responses never enter the bound.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.M5

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open Groups PeriodBounds HodgeBounds Transport Schanuel Circuit
open DigitWindows Grid CircleSeed OrdinaryTree LeafSeat HodgeState
open Filter
open scoped Alphabet

universe u

section Page

variable {Λ : Type u} {sh : Λ → BlockShape}
    {B : Type} {I : B → Type} {R : B → ℕ → Type}
    {data : Λ → PairedData} (r : SourceRecipe Λ)
    (p : ∀ l, BlockPage I R (sh l) (data l))

/-- Both kinds of additional anchor contribute zero. -/
theorem error_on_page {K : Region} {a : Arena}
    (x y : BlockStates I R a) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ l j, ((p l).blocks j).error x y ^ 2 ≤ c) :
    ∀ j, ((r.page K p).blocks j).error x y ^ 2 ≤ c := by
  induction r with
  | leaf l => exact h l
  | plus p q hp hq =>
    rintro (i | j)
    · exact hp i
    · exact hq j
  | cold p n hp =>
    rintro (i | j)
    · exact hp i
    · exact (zero_pow (by decide : 2 ≠ 0)).le.trans hc
  | hot n q hq =>
    rintro (i | j)
    · exact (zero_pow (by decide : 2 ≠ 0)).le.trans hc
    · exact hq j

end Page

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch}
    {W : ∀ i, LocalScale (Q.engine i).arena} {N : ℕ} {vr : Grid.Rates}
    {Λ : Type u} (r : SourceRecipe Λ)
    {B : Type} [Fintype B] {I : B → FI} (n : Λ → FI)

local notation "shape₀" => r.shape (fun l => LeafSeat.shape (n l))

/-- One comparison for all marked leaf assignments on the prescribed
page. The product of the maximal rank and page length is fixed before
choosing any grades. -/
theorem sheet_errors (rep : Q.Represents W) (G : GridInputs.Layer Q N vr)
    {η : ℝ} (hη : 0 < η) :
    letI := Fintype.ofFinite (shape₀).J
    ∀ᶠ i in Q.Z.U.toFilter, ∀ (R : B → ℕ → Type) (band : ℕ → Region)
      (seats : ∀ l, LeafSeat I R band (n l)) (f : HodgeState.Flags (cols I) R),
      (∀ l, let x := f (seats l).block (band i) ((seats l).grade i)
            x.Regular ∧ x.B.L < N) →
      let notes := fun s : LocalScale (Q.engine i).arena =>
        (fun b K q => recenter (f b K q) (fun j => s (j, -j)) K :
          BlockStates (cols I) R (Q.engine i).arena)
      let page := r.page (band i) (fun l => (seats l).page i)
      ∑ j, (page.blocks j).error (notes (W i)) (notes (G.sheet i)) ^ 2 ≤
        (η * √(Real.log (Q.Z.K.height i))) ^ 2 := by
  let := Fintype.ofFinite (shape₀).J
  let m := Finset.univ.sup fun b => Fintype.card (cols I b)
  let d := (Fintype.card (shape₀).J : ℝ) * m
  let δ := η ^ 2 / (d + 1)
  have hd : 0 ≤ d := by unfold d; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have cost : d * δ ≤ η ^ 2 := by
    rw [show d * δ = d * η ^ 2 / (d + 1) from (mul_div_assoc ..).symm]
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith [sq_nonneg η])
  filter_upwards [sheet_sites rep G hδ, Q.Z.grows.eventually (eventually_gt_atTop 1)]
    with i hs hk R band seats f hf x page
  have hl : 0 ≤ Real.log (Q.Z.K.height i) := (Real.log_pos hk).le
  let c := (m : ℝ) * (δ * Real.log (Q.Z.K.height i))
  have hc : 0 ≤ c := by unfold c; positivity
  have h (l : Λ) (j : (LeafSeat.shape (n l)).J) :
      (((seats l).page i).blocks j).error (x (W i)) (x (G.sheet i)) ^ 2 ≤ c := by
    cases j with
    | inl => exact (zero_pow (by decide : 2 ≠ 0)).le.trans hc
    | inr =>
      have h₁ : Fintype.card (cols I (seats l).block) ≤ m :=
        Finset.le_sup (f := fun b => Fintype.card (cols I b)) (Finset.mem_univ _)
      refine (recenter_on_sheets hs (f _ _ ((seats l).grade i))
        (hf l).1 (Nat.le_sub_one_of_lt (hf l).2) (band i)).trans ?_
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) (by positivity)
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => error_on_page r _ (K := band i) _ _ hc h j)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, Real.sq_sqrt hl]
  exact le_trans (le_of_eq (show (Fintype.card (shape₀).J : ℝ) * c =
      d * δ * Real.log (Q.Z.K.height i) by unfold d c; ring))
    (mul_le_mul_of_nonneg_right cost hl)

end SectionConjecture.LogBound.SeedEstimates.M5
