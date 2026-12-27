import SectionConjecture.LogBound.GatedTrees.Pair
import SectionConjecture.LogBound.InternalSheets.GateEndpoints
import SectionConjecture.LogBound.MarkedCatalogue.BankDimension
import SectionConjecture.LogBound.MarkedCatalogue.EntryGates
import SectionConjecture.LogBound.SignalTerms.Rows

/-!
# The format of the unsigned row on the original bank

Lemma 22.1 and (22.3), Addendum Props. 38–40, trmean 37–88 and
135–180. A temperature list in wire units controls both the heated
sites and the port radius. Count the two fills in addition to the
compiled leaves. Reserve the strike on the unshifted scores of both
operands to allow either order.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel.Presentation Schanuel.Pairing Pivot
open PriceRows FullRows MarkedCatalogue
open scoped Classical

namespace Scored.Bank

variable {X : Type} [Fintype X] {B : Bank X} {d : Level} {N : ℝ}

/-- Raw sites from a bounded temperature list. The heating step
can be smaller than the cloud temperature. -/
def Heated (B : Bank X) (d : Level) (N : ℝ) : Prop :=
  ∃ (s : ℝ) (T : Finset ℝ), |s| ≤ d.lam ∧ (T.card : ℝ) ≤ N ∧
    (∀ t ∈ T, |t| ≤ d.k * N) ∧ B.sites ⊆ T.image (fun t => t * s)

/-- The ordinary two heated slots, with any number of other slots
at zero. Repeated sites cost a single flag. -/
theorem Heated.of_pair {s u v : ℝ} (hN : 3 ≤ N) (hs : |s| ≤ d.lam)
    (hu : |u| ≤ d.k * N) (hv : |v| ≤ d.k * N)
    (hy : B.sites ⊆ {0, u * s, v * s}) : B.Heated d N := by
  refine ⟨s, {0, u, v}, hs, ?_, ?_, ?_⟩
  · have hc : ({0, u, v} : Finset ℝ).card ≤ 3 :=
      (Finset.card_insert_le ..).trans (Nat.succ_le_succ
        ((Finset.card_insert_le ..).trans (by simp)))
    exact (Nat.cast_le.mpr hc).trans (by norm_num; exact hN)
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact (abs_zero.le.trans (abs_nonneg _)).trans hu
    · exact hu
    · exact hv
  · simpa only [Finset.image_insert, Finset.image_singleton, zero_mul] using hy

theorem Heated.count (h : B.Heated d N) : (B.sites.card : ℝ) ≤ N := by
  obtain ⟨s, T, -, hT, -, hY⟩ := h
  exact (Nat.cast_le.mpr ((Finset.card_le_card hY).trans Finset.card_image_le)).trans hT

theorem Heated.site (h : B.Heated d N) (y : ℝ) (hy : y ∈ B.sites) :
    |y| ≤ d.lam * d.k * N := by
  obtain ⟨s, T, hs, -, ht, hY⟩ := h
  obtain ⟨t, h, rfl⟩ := Finset.mem_image.mp (hY hy)
  rw [abs_mul, mul_comm, mul_assoc]
  exact mul_le_mul hs (ht t h) (abs_nonneg _) d.lam_pos.le

/-- The bank covers the net support. The layout also tests the origin. -/
theorem Heated.radius (h : B.Heated d N) : B.W.gen.portLayout.rad ≤ d.lam * d.k * N := by
  rw [PortLayout.rad_le_iff]
  intro y hy
  rcases (PortLayout.mem_sites _ _).mp hy with rfl | hy
  · rw [abs_zero]
    exact (abs_nonneg _).trans (h.site B.anchor B.anchor.2)
  exact h.site y (B.cover hy)

end Scored.Bank

namespace FullRows.RowData

variable {L K : Type} [Fintype L] [Field K] [NumberField K] {e : L → ℕ+}
  {k D H N M : ℝ} {b j n R : ℕ} {hk : 2 ≤ k}
  {r : RowData L K} {s : GrowthBudget K e}

/-- The same bank supplies the port layout, the set of flags and
the physical dimension count. All addresses may use different banks. -/
def OnBank (r : RowData L K) (hk : 2 ≤ k) (b j : ℕ) (D N : ℝ) : Prop :=
  ∃ (X : Type) (_ : Fintype X) (B : Scored.Bank X),
    r.M = B.W.gen.portLayout ∧ r.Y = B.sites ∧
    B.Heated (units hk b j) N ∧ BankSize k b j D X

/-- Check the one score vector at zero strike, including both fills. -/
def Scores (r : RowData L K) (R H : ℝ) : Prop :=
  ∀ z, |canonicalScore r.u r.v 0 r.C₁ r.C₂ z| ≤ R * H

omit [Fintype L] [NumberField K] in
/-- The two extra columns are outside the two trees, even for
the smallest term pair. -/
theorem columns (hn : r.u.size + r.v.size ≤ n) :
    Fintype.card (Cols r.u r.v) + 2 ≤ n + 2 := by
  simp only [Cols, Fintype.card_sum, Branch.card_leaves]
  exact Nat.add_le_add_right hn _

/-- All scale and width tests of a marked row, prior to applying a
sign, reversing the comparison or charging any numerical strike. -/
theorem AtMesh.of_bank (g : r.OnBank hk b j D N) (hd : 8 * D + 2 ≤ N)
    (hn : r.u.size + r.v.size ≤ n) (hn' : (n : ℝ) + 2 ≤ N)
    (hs : r.Scores (signal k j) H) (hm : H + M ≤ N)
    (hp : ∀ i, s.Carries (r.point i)) (hl : s.Carries r.L₁) (hr : s.Carries r.L₂)
    (hw : Fintype.card (Rows r.u r.v) ≤ R) :
    r.AtMesh (units hk b j) N M s R := by
  obtain ⟨X, f, B, hB, hY, ht, hX⟩ := g
  have hc : (Fintype.card (Cols r.u r.v) : ℝ) + 2 ≤ (n : ℝ) + 2 := by
    exact_mod_cast columns hn
  have h : ∀ z, |canonicalScore r.u r.v 0 r.C₁ r.C₂ z| ≤ (units hk b j).R * (N - M) :=
    fun z => (hs z).trans (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hm)
      (units hk b j).R_pos.le)
  refine ⟨hp, hl, hr, hc.trans hn', ?_, ?_, ?_, ?_, fun l => h (.inl (.inl l)), ?_,
    h (.inr false), ?_, hw⟩
  · rw [hY]
    exact ht.count
  · rw [hB]
    exact ht.radius
  · rw [hY]
    exact ht.site
  · rw [hB]
    exact (hX.dimension hk B).trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  · intro l
    simpa only [canonicalScore_right, sub_zero] using h (.inl (.inr l))
  · simpa only [canonicalScore_fill₂, sub_zero] using h (.inr true)

end FullRows.RowData

namespace InternalSheets.SheetRow

variable {X I J L K : Type} [Fintype X] [Fintype L] [Field K] [NumberField K]
    {u v : Term (Atom I J)} {B : Scored.Bank X}

/-- Use the bank already installed on the physical sheet, before the
identification of either evaluation with the measured prices. -/
theorem onBank (a : SheetRow B u v L K) {k N D : ℝ} {hk : 2 ≤ k} {b j : ℕ}
    (ht : B.Heated (units hk b j) N) (hx : BankSize k b j D X) :
    a.data.OnBank hk b j D N :=
  ⟨X, inferInstance, B, rfl, rfl, ht, hx⟩

end InternalSheets.SheetRow

namespace GatedTrees.Pair

variable {α : Type} {C K ζ : ℝ} {hC : 0 < C} (P : Pair α hC K ζ)

/-- Take a single maximum over the leaves of the two unit-scale
instructions and their two fills. The compiled scores need not be
bounded by the width of the final strip. -/
private theorem shifts :
    ∃ H : ℝ, ∀ R : ℝ, 0 < R → ∀ i,
      (∀ l, |((Branch.compile (P.term R i)).label l).2| ≤ R * H) ∧
      |P.radius R i| ≤ R * H := by
  let Y := Σ i, (Branch.compile (P.term 1 i)).L
  obtain ⟨h, hh⟩ := (Set.finite_range fun l : Y =>
    |((Branch.compile (P.term 1 l.1)).label l.2).2|).bddAbove
  obtain ⟨g, hg⟩ := (Set.finite_range fun i => |P.radius 1 i|).bddAbove
  refine ⟨max h g, fun R hR i => ⟨?_, ?_⟩⟩
  · unfold term
    rw [SignalTerms.Tree.raw _ _ _ _ hR, SignalTerms.base]
    intro l
    change |R * (((Branch.compile (P.term 1 i)).label l).2 + 0)| ≤ _
    rw [add_zero, abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left
      ((hh (Set.mem_range_self (⟨i, l⟩ : Y))).trans (le_max_left _ _)) hR.le
  · have hi : |P.radius 1 i| ≤ g := hg (Set.mem_range_self i)
    rw [radius, one_mul] at hi
    rw [radius, abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (hi.trans (le_max_right _ _)) hR.le

/-- The sizes, exact row charge and signal-unit score bound may all
be fixed before specifying the cloud or deciding the order. -/
theorem row_format :
    ∃ H : ℝ, ∀ R : ℝ, 0 < R → ∀ i : Bool,
      (P.term R i).size + (P.term R (!i)).size =
        (P.term 1 false).size + (P.term 1 true).size ∧
      Fintype.card (Rows (P.term R i) (P.term R (!i))) =
        Fintype.card (Rows (P.term 1 false) (P.term 1 true)) ∧
      ∀ z, |canonicalScore (P.term R i) (P.term R (!i)) 0
        (P.radius R i) (P.radius R (!i)) z| ≤ R * H := by
  obtain ⟨H, h⟩ := P.shifts
  refine ⟨H, fun R hR i => ⟨?_, ?_, ?_⟩⟩
  · have hf (y : Bool) : (P.term R y).size = (P.term 1 y).size :=
      (P.tree y).format _ _ _ hR
    rw [hf, hf]
    cases i <;> simp [Nat.add_comm]
  · have he (y : Bool) : Fintype.card (Branch.compile (P.term R y)).E =
        Fintype.card (Branch.compile (P.term 1 y)).E := by
      unfold term
      rw [SignalTerms.Tree.raw _ _ _ _ hR, SignalTerms.base]
      rfl
    simp only [Rows, Fintype.card_sum, Fintype.card_option, he]
    cases i <;> simp [Nat.add_comm]
  · intro z
    obtain ⟨hl, hl'⟩ := h R hR i
    obtain ⟨hr, hr'⟩ := h R hR (!i)
    simpa only [abs_zero, add_zero] using
      abs_canonicalScore_le (q := 0) hl hr hl' hr' z

end GatedTrees.Pair
end
end SectionConjecture.LogBound
