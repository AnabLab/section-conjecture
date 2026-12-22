import SectionConjecture.LogBound.Flags.Annihilator
import SectionConjecture.LogBound.Flags.Grid

/-!
# The simultaneous character chart in Lemma 15.1

The two rows have changes of top (0,1) for the single subgroup Y,
(j,j) for the flag D, and (j,j+1) for the convolution. We record
changes in units of the reading time.
-/

namespace SectionConjecture.LogBound.Flags

noncomputable section

variable {A : Type} [AddCommGroup A] {n : ℕ}

structure Profile where
  u : ℕ → ℕ
  v : ℕ → ℕ

namespace Profile

def zero : Profile := ⟨fun _ => 0, fun _ => 0⟩
def row : Profile := ⟨fun _ => 0, fun _ => 1⟩
def col : Profile := ⟨id, id⟩
def merged : Profile := ⟨id, fun j => j+1⟩
def twice (p : Profile) : Profile := ⟨fun j => 2 * p.u j, fun j => 2 * p.v j⟩

def Fits (p : Profile) (n cap : ℕ) : Prop := ∀ j < n, p.u j ≤ cap ∧ p.v j ≤ cap

end Profile

/-- A bijection onto the product of the ranges of the first n coordinate
pairs. We state injectivity and independent prescription separately. -/
structure Chart (A : Type) [AddCommGroup A] (n : ℕ) where
  u : ℕ → AddChar A ℂ → AddChar A ℂ
  v : ℕ → AddChar A ℂ → AddChar A ℂ
  independent : Independent ⊤ n u v
  inj : ∀ x y, Same n u 0 x y → Same n v 0 x y → x = y

/-- The coordinates at temperature ≥ i distinguish restrictions to Dᵢ. -/
def Chart.Reads (c : Chart A n) (D : Chain A) (p : Profile) : Prop :=
  ∀ i x y, x - y ∈ ann (D i) ↔
    (∀ j < n, i ≤ p.u j → c.u j x = c.u j y) ∧
    (∀ j < n, i ≤ p.v j → c.v j x = c.v j y)

variable {D : Chain A} {Y : AddSubgroup A}

abbrev LabelGrid (Y : AddSubgroup A) (D : Chain A) (n : ℕ) :=
  Grid (ann Y) (fun j => ann (D j)) n

namespace LabelGrid

variable (g : LabelGrid Y D n) (h : Flag D n)

def chart (g : LabelGrid Y D n) (h : Flag D n) : Chart A n where
  u := g.u
  v := g.v
  independent := by
    have ht := g.independent
    simpa only [h.stop, ann_bot] using ht
  inj := by
    intro x y hx hy
    have hm (z : AddChar A ℂ) : z ∈ ann (D n) := by simp [h.stop, ann_bot]
    have e := (g.both x (hm x) y (hm y) 0 (Nat.zero_le _)).mpr ⟨hx, hy⟩
    simpa only [h.start, ann_top, AddSubgroup.mem_bot, sub_eq_zero] using e

/-- Lemma 15.1 (`lem:convolution`), restriction to the single subgroup.
For i = 1 use `g.second` at j = 0. For i = 0 all coordinates matter
and for i ≥ 2 none do. -/
theorem row : (chart g h).Reads (single Y) Profile.row := by
  have hm (z : AddChar A ℂ) : z ∈ ann (D n) := by simp [h.stop, ann_bot]
  intro i x y
  match i with
  | 0 =>
    simpa [single, Profile.row, chart, Same, h.start] using
      g.both x (hm x) y (hm y) 0 (Nat.zero_le n)
  | 1 =>
    simpa [single, Profile.row, chart, Same, h.start, ann_top, sup_bot_eq] using
      g.second x (hm x) y (hm y) 0 (Nat.zero_le n)
  | i+2 => simp [single, Profile.row, ann_bot]

/-- Lemma 15.1 (`lem:convolution`), restriction to the flag. Use
`g.both` for i ≤ n. Later groups vanish by antitonicity. -/
theorem col : (chart g h).Reads D Profile.col := by
  have hm (z : AddChar A ℂ) : z ∈ ann (D n) := by simp [h.stop, ann_bot]
  intro i x y
  simp only [Profile.col, id, chart]
  rcases le_or_gt i n with hi | hi
  · rw [g.both x (hm x) y (hm y) i hi]
    constructor <;> rintro ⟨H1, H2⟩ <;> exact ⟨fun j a b => H1 j b a, fun j a b => H2 j b a⟩
  · have hD : D i = ⊥ := le_bot_iff.mp (h.stop ▸ h.down hi.le)
    simp only [hD, ann_bot, AddSubgroup.mem_top, true_iff]
    exact ⟨fun j hj hij => absurd hij (by omega), fun j hj hij => absurd hij (by omega)⟩

variable [Finite A]

/-- Lemma 15.1 (`lem:convolution`), the diagonal restriction.
At i+1 use `ann_sup` and `ann_inf`. The two conditions from
`g.both` at i+1 and `g.second` at i require the first row from
i+1 on, the second from i on. At i = n there are no coordinates
left in either row. -/
theorem diagonal : (chart g h).Reads (push Y D) Profile.merged := by
  have hm (z : AddChar A ℂ) : z ∈ ann (D n) := by simp [h.stop, ann_bot]
  intro i x y
  simp only [Profile.merged, id, chart]
  cases i with
  | zero =>
    rw [show push Y D 0 = D 0 from h.start.symm, g.both x (hm x) y (hm y) 0 (Nat.zero_le _)]
    constructor <;> rintro ⟨H1, H2⟩
    · exact ⟨fun j a b => H1 j b a, fun j a _ => H2 j (Nat.zero_le _) a⟩
    · exact ⟨fun j a b => H1 j b a, fun j a b => H2 j b (Nat.zero_le _)⟩
  | succ i =>
    rcases le_or_gt (i+1) n with hi | hi
    · simp only [push, ann_sup, ann_inf, AddSubgroup.mem_inf]
      rw [g.both x (hm x) y (hm y) (i+1) hi, g.second x (hm x) y (hm y) i (by omega)]
      constructor
      · rintro ⟨⟨H1, -⟩, H2⟩
        exact ⟨fun j a b => H1 j b a, fun j a b => H2 j (by omega) a⟩
      · rintro ⟨H1, H2⟩
        exact ⟨⟨fun j a b => H1 j b a, fun j a b => H2 j b (by omega)⟩,
          fun j a b => H2 j b (by omega)⟩
    · have hD (k : ℕ) (hk : n ≤ k) : D k = ⊥ := le_bot_iff.mp (h.stop ▸ h.down hk)
      simp only [push, hD (i+1) hi.le, hD i (by omega), inf_bot_eq, sup_bot_eq, ann_bot,
        AddSubgroup.mem_top, true_iff]
      exact ⟨fun j hj hij => absurd hij (by omega), fun j hj hij => absurd hij (by omega)⟩

end LabelGrid

/-- A simultaneous chart for the single subgroup, the flag and their
convolution. No splitting by group homomorphisms occurs. -/
theorem simultaneous [Finite A] (Y : AddSubgroup A) (h : Flag D n) :
    ∃ c : Chart A n, c.Reads (single Y) Profile.row ∧ c.Reads D Profile.col ∧
      c.Reads (push Y D) Profile.merged := by
  have hK : Monotone (fun j => ann (D j)) := fun _ _ hij => ann_anti (h.down hij)
  obtain ⟨g⟩ := Grid.exists_grid (ann Y) hK n
  exact ⟨LabelGrid.chart g h, LabelGrid.row g h, LabelGrid.col g h, LabelGrid.diagonal g h⟩

end
end SectionConjecture.LogBound.Flags
