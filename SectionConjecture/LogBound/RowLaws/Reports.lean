import SectionConjecture.LogBound.RowLaws.Screen
import SectionConjecture.LogBound.JointPlan.Catalogue

/-!
# Registering a finite list of arithmetic functions

Section 23.8 and Lemma 22.4 (`lem:fixed5`).
Use the original joint sample for the particular mesh and replica.
-/

namespace SectionConjecture.LogBound.RowLaws

noncomputable section

open JointPlan Sampling Planning Flags
attribute [local instance] Model.space Model.prob Model.aux Model.markov

variable {B : Model} {h n m q b j : ℕ} {w : JointPlan.Source B b h}
  {rows : Fin n → Entry w} {z : B.Point b} {W A e : ℝ}

/-- Register a price on the actual sample, allowing any later
increase of the fixed threshold. -/
def Paid (rows : Fin n → Entry w) (z : B.Point b) (W A e : ℝ) : Prop :=
  ∀ a, A ≤ a → Charged (fun v => (rows v).cost z) W a e

/-- Exact zeros need no price. -/
theorem Paid.zero : Paid rows z W A 0 :=
  fun _ _ => Or.inl rfl

/-- A listed pointwise bound covers any smaller error. -/
theorem Paid.upper {Z u : ℝ} (i : Fin n) (hi : (rows i).cost z = Z * u)
    (hZ : 0 ≤ Z) (hw : 5 * W ≤ A * Z) (hW : 0 < W) (hu : 0 ≤ u) (he : e ≤ u) :
    Paid rows z W A e :=
  fun _ ha => Charged.upper i hi (hw.trans (mul_le_mul_of_nonneg_right ha hZ)) hW hu he

/-- Pass the same enlarged allowance to all four or five
charges, with one positive part on the internal mean. -/
theorem paid_entries {x : Signed.Block m} {Rp Rc : ℝ} {a : Test}
    (h : Entries x Rp Rc a (Paid rows z W A)) (η : ℝ) (hη : A ≤ η) :
    Entries x Rp Rc a (Charged (fun v => (rows v).cost z) W η) := by
  simp only [Entries] at h ⊢
  split_ifs at h ⊢
  · obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
    exact ⟨h₀ η hη, h₁ η hη, h₂ η hη, h₃ η hη, h₄ η hη⟩
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := h
    exact ⟨h₀ η hη, h₁ η hη, h₂ η hη, h₃ η hη⟩

variable (u : Batch B h n q)

/-- A tabulated function on the original sample. Verify only
on the actual points where the extra conditions, exception test
and all the numerical tests have succeeded. -/
structure Report (u : Batch B h n q) (j b m : ℕ) where
  a : Test
  strike : ℝ
  Rp : ℝ
  Rc : ℝ
  weight : ℝ
  allowance : ℝ
  read : B.Point b → Signed.Block m
  paid : ∀ z, (u.lists b j).extra z → z ∉ (u.lists b j).exception →
    (∀ i, ((u.lists b j).entry i).cost z < 1) →
    Entries (read z) Rp Rc a (Paid (u.lists b j).entry z weight allowance)

variable {u}

/-- No modification on a null set is made at a selected point. -/
def Report.probe (v : Report u j b m) : Probe u.stage.setup j b m where
  a := v.a
  q := v.strike
  Rp := v.Rp
  Rc := v.Rc
  weight := v.weight
  allowance := v.allowance
  read := v.read
  charges z hz := by
    obtain ⟨he, hx, hp⟩ := (u.lists b j).success (x := z) hz
    exact paid_entries (rows := (u.lists b j).entry) (v.paid z he hx hp)

/-- One finite list of functions for each replica and cloud
index. There is no second union bound over these functions. -/
structure Reports (u : Batch B h n q) where
  I : ℕ → ℕ → Type
  [small : ∀ j b, Finite (I j b)]
  length : ∀ j b, I j b → ℕ
  report : ∀ j b i, Report u j b (length j b i)

attribute [local instance] Reports.small

/-- The original catalogue at these parameters. -/
def Reports.book (v : Reports u) : Catalogue u.stage.setup where
  entries j b := Set.range fun i => ⟨_, (v.report j b i).probe⟩
  finite _ _ := Set.finite_range _

end
end SectionConjecture.LogBound.RowLaws
