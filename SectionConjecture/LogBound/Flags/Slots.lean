import SectionConjecture.LogBound.Flags.Registers

/-!
# The three group calculations of Lemma 16.1

We keep zero terms and repetitions. In particular the last interval has
no unrestricted next term in F. The final level is already in ph, and
this is exactly what is needed at this endpoint.
-/

namespace SectionConjecture.LogBound.Flags

noncomputable section

variable {A : Type} [AddCommGroup A]

/-- A flag supported at positions strictly less than n. -/
structure Flag (D : Chain A) (n : ℕ) : Prop where
  start : D 0 = ⊤
  down : Antitone D
  stop : D n = ⊥

/-- Lemma 15.1 (`lem:convolution`) for the flag operation used
in Lemma 16.1. Check successive terms, including 0, and the last
position using antitonicity. -/
theorem Flag.push {D : Chain A} {n : ℕ} (h : Flag D n) (Y : AddSubgroup A) :
    Flag (Flags.push Y D) (n+1) := by
  refine ⟨rfl, antitone_nat_of_succ_le fun i => ?_, ?_⟩
  · cases i with
    | zero => exact le_top
    | succ i => exact sup_le_sup (h.down i.succ.le_succ) (inf_le_inf_left _ (h.down i.le_succ))
  · have h' : D (n+1) = ⊥ := eq_bot_iff.2 (h.stop ▸ h.down n.le_succ)
    simp [Flags.push, h', h.stop]

namespace Registers

variable (r : Registers)

/-- Membership after inserting the two-register shear. -/
theorem mem_pair {a : r.A} {b : r.B} {U : AddSubgroup r.A} {V : AddSubgroup r.B} :
    (a, b) ∈ r.pair U V ↔ a - r.f b ∈ U ∧ b ∈ V := by
  constructor
  · rintro ⟨⟨x,y⟩, h, he⟩
    change (x + r.f y, y) = (a,b) at he
    cases he
    simpa [AddSubgroup.mem_prod] using h
  · rintro ⟨ha,hb⟩
    exact ⟨(a - r.f b, b), ⟨ha,hb⟩, Prod.ext (sub_add_cancel _ _) rfl⟩

/-- Membership before the shear. The inclusion is only injective. -/
theorem mem_present {q : r.Q} {b : r.B} {U : AddSubgroup r.Q} {V : AddSubgroup r.B} :
    r.inc (q,b) ∈ r.present U V ↔ q ∈ U ∧ b ∈ V := by
  rw [present, AddSubgroup.mem_map]
  constructor
  · rintro ⟨x,h,he⟩
    rw [r.inj he] at h
    exact h
  · exact fun h => ⟨_,h,rfl⟩

/-- Lemma 16.1 (`lem:slot`), F is a descending flag with s+3
positions including position 0. At the first digit cut only the
Q coordinate is free. This includes s = 0. -/
theorem flag_F : Flag r.F (r.s+3) := by
  refine ⟨rfl, antitone_nat_of_succ_le fun i => ?_, by simp [F]⟩
  match i with
  | 0 => exact le_top
  | 1 => exact AddSubgroup.prod_mono le_rfl le_top
  | 2 =>
    show (if 0 < r.s then r.copy (r.U 1) else ⊥) ≤ _
    split_ifs
    · exact AddSubgroup.prod_mono (AddSubgroup.map_mono (AddSubgroup.prod_mono le_top bot_le))
        bot_le
    · exact bot_le
  | j+3 =>
    simp only [F]
    split_ifs with h1 h2
    · exact AddSubgroup.prod_mono
        (AddSubgroup.map_mono (AddSubgroup.prod_mono (r.down (by omega)) le_rfl)) le_rfl
    · omega
    · exact bot_le
    · exact bot_le

/-- Lemma 16.1 (`lem:slot`), first term of W. The C,N variables from
the second copy free the pair X,N=−X, while F₁ has full second slot. -/
theorem w_one : r.F 1 ⊔ r.H = r.S.prod ⊤ := by
  apply le_antisymm
  · refine sup_le (AddSubgroup.prod_mono (AddSubgroup.map_mono
      (AddSubgroup.prod_mono le_rfl (AddSubgroup.prod_mono le_rfl bot_le))) le_top) ?_
    rintro _ ⟨⟨_, c0, x0, n0, o0⟩, ⟨⟨⟨q, _⟩, ⟨hq, z, rfl⟩, rfl⟩, -, hx0, -, ho0⟩, rfl⟩
    obtain rfl : x0 = 0 := hx0
    obtain rfl : o0 = 0 := ho0
    simp [shear, f, opposite, ← map_add, mem_present, S, free, AddSubgroup.mem_prod]
  · rintro ⟨_, b⟩ ⟨⟨⟨q, c0, x0, n0, o0⟩, ⟨-, hb⟩, rfl⟩, -⟩
    obtain rfl : o0 = 0 := hb.2.2.2
    rw [AddSubgroup.mem_sup]
    refine ⟨(r.inc (q, c0, 0, 0, 0), b - (0, 0, x0 + n0, 0)), ?_,
      (r.inc (0, 0, x0, n0, 0), (0, 0, x0 + n0, 0)), ?_, ?_⟩
    · simp [F, mem_present, plus, c, AddSubgroup.mem_prod]
    · rw [H, mem_pair]
      simp [f, ← map_sub, mem_present, G, cn, AddSubgroup.mem_prod, opposite]
    · simp [← map_add]

/-- Lemma 16.1 (`lem:slot`), second term of W. In H ∩ F₁,
the constraint on X forces the opposite pair to vanish. Then the
first coordinate forces the second N to vanish too. -/
theorem w_two : r.H ⊓ r.F 1 ≤ r.F 2 := by
  rintro _ ⟨⟨⟨_, c0, x0, n0, o0⟩, ⟨⟨⟨q, _⟩, ⟨hq, z, rfl⟩, rfl⟩, -, hx0, -, ho0⟩, rfl⟩, ha, -⟩
  obtain rfl : x0 = 0 := hx0
  obtain rfl : o0 = 0 := ho0
  simp [shear, f, opposite, ← map_add, mem_present, plus, c, AddSubgroup.mem_prod] at ha
  obtain ⟨rfl, h⟩ := ha
  rw [neg_zero, zero_add] at h
  subst h
  simp [shear, f, ← map_add, mem_present, plus, c, F, cxo, AddSubgroup.mem_prod]

/-- Lemma 16.1 (`lem:slot`), third term of W. H ∩ F₂ retains only C
on B and ph on Q. For s = 0 use `last` and `start` to see D₀ is the
ph subgroup on Q even though F₃ is zero. -/
theorem w_three : r.F 3 ⊔ (r.H ⊓ r.F 2) = r.pair (r.D 0) r.c := by
  have key : ∀ q ∈ r.ph, ∀ c0 : r.C,
      (r.inc (q, 0) + r.f (c0, 0), ((c0, 0) : r.B)) ∈ r.H ⊓ r.F 2 := by
    intro q hq c0
    refine ⟨⟨(r.inc (q, 0), (c0, 0)), ⟨⟨(q, 0), ⟨hq, zero_mem _⟩, rfl⟩, ?_⟩, rfl⟩, ?_⟩
    · simp [cn, AddSubgroup.mem_prod]
    · simp [F, f, ← map_add, mem_present, plus, c, cxo, AddSubgroup.mem_prod]
  apply le_antisymm
  · refine sup_le ?_ ?_
    · show (if 0 < r.s then r.copy (r.U 1) else ⊥) ≤ _
      split_ifs
      · rintro ⟨_, b⟩ ⟨⟨⟨q, b'⟩, ⟨hq, hb'⟩, rfl⟩, hb⟩
        obtain rfl : b' = 0 := hb'
        obtain rfl : b = 0 := hb
        exact ⟨(r.inc (q, 0), 0), ⟨⟨(q, 0), ⟨AddSubgroup.mem_sup_right hq, zero_mem _⟩, rfl⟩,
          zero_mem _⟩, by simp [shear]⟩
      · exact bot_le
    · rintro _ ⟨⟨⟨_, c0, x0, n0, o0⟩, ⟨⟨⟨q, _⟩, ⟨hq, z, rfl⟩, rfl⟩, -, hx0, -, ho0⟩, rfl⟩, ha, -⟩
      obtain rfl : x0 = 0 := hx0
      obtain rfl : o0 = 0 := ho0
      simp [shear, f, opposite, ← map_add, mem_present, plus, c, AddSubgroup.mem_prod] at ha
      obtain ⟨rfl, h⟩ := ha
      rw [neg_zero, zero_add] at h
      subst h
      refine ⟨(r.inc (q, 0), (c0, 0, 0, 0)), ⟨⟨(q, 0), ⟨?_, zero_mem _⟩, ?_⟩, ?_⟩, ?_⟩
      · exact AddSubgroup.mem_sup_left ⟨hq, r.start ▸ trivial⟩
      · simp
      · simp [c, AddSubgroup.mem_prod]
      · simp [shear, f, ← map_add]
  · rintro ⟨a, c0, b⟩ h
    rw [mem_pair] at h
    obtain ⟨⟨⟨q, b'⟩, ⟨hq, hb'⟩, he⟩, -, hb⟩ := h
    obtain rfl : b' = 0 := hb'
    obtain rfl : b = 0 := hb
    obtain rfl : a = r.inc (q, 0) + r.f (c0, 0) := by rw [he, sub_add_cancel]
    obtain ⟨q1, hq1, q2, hq2, rfl⟩ := AddSubgroup.mem_sup.1 hq
    have e : r.inc (q1 + q2, 0) = r.inc (q2, 0) + r.inc (q1, 0) := by
      rw [← map_add]; simp [add_comm]
    by_cases hs : 0 < r.s
    · refine AddSubgroup.mem_sup.2 ⟨(r.inc (q2, 0), 0), ?_, _, key q1 hq1.1 c0, ?_⟩
      · simp only [F, if_pos hs]
        exact ⟨⟨(q2, 0), ⟨hq2, zero_mem _⟩, rfl⟩, zero_mem _⟩
      · rw [e]; ext <;> simp [add_assoc]
    · refine AddSubgroup.mem_sup_right ?_
      exact key _ (add_mem hq1.1 (r.last (by rwa [show r.s = 0 by omega]))) c0

/-- Lemma 16.1 (`lem:slot`), tail of W. Work separately at j+1 < s,
j+1 = s, and j ≥ s. In the middle case the next level is already in
ph by `last` and in the current level by `down`. -/
theorem w_tail (j : ℕ) : r.F (j+4) ⊔ (r.H ⊓ r.F (j+3)) = r.W (j+4) := by
  have hH : ∀ k, r.H ⊓ r.copy (r.U k) = r.copy (r.present (r.ph ⊓ r.level k) ⊥) := by
    intro k
    apply le_antisymm
    · rintro _ ⟨⟨⟨_, c0, x0, n0, o0⟩, ⟨⟨⟨q, _⟩, ⟨hq, z, rfl⟩, rfl⟩, -⟩, rfl⟩, ha, hb⟩
      change ((c0, x0, n0, o0) : r.B) = 0 at hb
      simp only [Prod.mk_eq_zero] at hb
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hb
      simp [shear, f, opposite, ← map_add, mem_present, U] at ha
      obtain ⟨hk, rfl⟩ := ha
      replace hq : q ∈ r.ph := hq
      simp [shear, f, ← map_add, copy, mem_present, AddSubgroup.mem_prod, hq, hk]
    · rintro ⟨_, b⟩ ⟨⟨⟨q, b'⟩, ⟨⟨hq1, hq2⟩, hb'⟩, rfl⟩, hb⟩
      obtain rfl : b' = 0 := hb'
      obtain rfl : b = 0 := hb
      exact ⟨⟨(r.inc (q, 0), 0), ⟨⟨(q, 0), ⟨hq1, zero_mem _⟩, rfl⟩, zero_mem _⟩, by simp [shear]⟩,
        ⟨(q, 0), ⟨hq2, zero_mem _⟩, rfl⟩, zero_mem _⟩
  have hcopy : ∀ X Y : AddSubgroup r.Q,
      r.copy (r.present X ⊥) ⊔ r.copy (r.present Y ⊥) = r.copy (r.present (X ⊔ Y) ⊥) := by
    intro X Y
    apply le_antisymm
    · exact sup_le
        (AddSubgroup.prod_mono (AddSubgroup.map_mono (AddSubgroup.prod_mono le_sup_left le_rfl))
          le_rfl)
        (AddSubgroup.prod_mono (AddSubgroup.map_mono (AddSubgroup.prod_mono le_sup_right le_rfl))
          le_rfl)
    · rintro ⟨_, b⟩ ⟨⟨⟨q, b'⟩, ⟨hq, hb'⟩, rfl⟩, hb⟩
      obtain rfl : b' = 0 := hb'
      obtain rfl : b = 0 := hb
      obtain ⟨q1, h1, q2, h2, rfl⟩ := AddSubgroup.mem_sup.1 hq
      exact AddSubgroup.mem_sup.2 ⟨(r.inc (q1, 0), 0),
        ⟨⟨(q1, 0), ⟨h1, zero_mem _⟩, rfl⟩, zero_mem _⟩, (r.inc (q2, 0), 0),
        ⟨⟨(q2, 0), ⟨h2, zero_mem _⟩, rfl⟩, zero_mem _⟩, by simp [← map_add]⟩
  simp only [F, W]
  by_cases h1 : j + 1 < r.s
  · rw [if_pos h1, if_pos (by omega), if_pos (by omega), hH, U, hcopy, D, sup_comm]
  · rw [if_neg h1, bot_sup_eq]
    by_cases h2 : j < r.s
    · rw [if_pos h2, if_pos h2, hH, D, sup_eq_left.2]
      have hl := r.last
      rw [show r.s = j + 1 by omega] at hl
      exact le_inf hl (r.down (by omega))
    · rw [if_neg h2, if_neg h2, inf_bot_eq]

theorem push_H : push r.H r.F = r.W := by
  funext i
  match i with
  | 0 => rfl
  | 1 => simpa only [push, F, W, inf_top_eq] using r.w_one
  | 2 => exact sup_eq_left.mpr r.w_two
  | 3 => exact r.w_three
  | j+4 => exact r.w_tail j

/-- Lemma 16.1 (`lem:slot`), Z. Unfold `push` at the first four
positions. Use `mem_pair` to remove the graph in W₃ with the help of
the U⁺ in W₂. All later W terms are in E. For the tail use Dⱼ₊₁ ≤ Dⱼ,
which follows from the definition and `down`. -/
theorem push_E : push r.E r.W = r.Z := by
  have hplus : r.plus ≤ r.S :=
    AddSubgroup.map_mono (AddSubgroup.prod_mono le_rfl (AddSubgroup.prod_mono le_rfl bot_le))
  have hf : ∀ y ∈ r.c, r.f y ∈ r.plus := fun y hy => ⟨(0, y), ⟨trivial, hy⟩, rfl⟩
  have hD : ∀ j, r.D (j+1) ≤ r.D j := fun j => AddSubgroup.map_mono
    (AddSubgroup.prod_mono (sup_le (inf_le_right.trans (le_sup_right))
      (le_sup_of_le_right (r.down j.succ.le_succ))) le_rfl)
  have hE : ∀ U : AddSubgroup r.A, r.copy U ≤ r.E := fun U =>
    AddSubgroup.prod_mono le_top le_rfl
  funext i
  match i with
  | 0 => rfl
  | 1 =>
    show r.S.prod ⊤ ⊔ (r.E ⊓ ⊤) = ⊤
    refine eq_top_iff.2 fun ⟨a, b⟩ _ => AddSubgroup.mem_sup.2
      ⟨(0, b), ⟨zero_mem _, trivial⟩, (a, 0), ⟨⟨trivial, zero_mem _⟩, trivial⟩, by simp⟩
  | 2 =>
    show r.plus.prod r.cxo ⊔ (r.E ⊓ r.S.prod ⊤) = r.S.prod r.cxo
    apply le_antisymm
    · refine sup_le (AddSubgroup.prod_mono hplus le_rfl) ?_
      rintro ⟨a, b⟩ ⟨⟨-, hb⟩, ha, -⟩
      obtain rfl : b = 0 := hb
      exact ⟨ha, zero_mem _⟩
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      exact AddSubgroup.mem_sup.2
        ⟨(0, b), ⟨zero_mem _, hb⟩, (a, 0), ⟨⟨trivial, zero_mem _⟩, ha, trivial⟩, by simp⟩
  | 3 =>
    show r.pair (r.D 0) r.c ⊔ (r.E ⊓ r.plus.prod r.cxo) = r.plus.prod r.c
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        exact ⟨add_mem (AddSubgroup.map_mono (AddSubgroup.prod_mono le_top bot_le) hx)
          (hf y hy), hy⟩
      · rintro ⟨a, b⟩ ⟨⟨-, hb⟩, ha, -⟩
        obtain rfl : b = 0 := hb
        exact ⟨ha, zero_mem _⟩
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      refine AddSubgroup.mem_sup.2 ⟨(r.f b, b), ⟨(0, b), ⟨zero_mem _, hb⟩, by simp [shear]⟩,
        (a - r.f b, 0), ⟨⟨trivial, zero_mem _⟩,
          (sub_mem ha (hf b hb) : a - r.f b ∈ r.plus), zero_mem _⟩, by simp⟩
  | 4 =>
    show (if 0 < r.s then r.copy (r.D 1) else ⊥) ⊔ (r.E ⊓ r.pair (r.D 0) r.c) =
      if 0 ≤ r.s then r.copy (r.D 0) else ⊥
    have h : r.E ⊓ r.pair (r.D 0) r.c = r.copy (r.D 0) := by
      apply le_antisymm
      · rintro ⟨a, b⟩ ⟨⟨-, hb⟩, h⟩
        obtain rfl : b = 0 := hb
        exact ⟨by simpa using (r.mem_pair.1 h).1, zero_mem _⟩
      · rintro ⟨a, b⟩ ⟨ha, hb⟩
        obtain rfl : b = 0 := hb
        exact ⟨⟨trivial, zero_mem _⟩, (mem_pair r).2 ⟨by simpa using ha, zero_mem _⟩⟩
    rw [h, if_pos (Nat.zero_le _), sup_eq_right]
    split_ifs
    · exact AddSubgroup.prod_mono (hD 0) le_rfl
    · exact bot_le
  | k+5 =>
    show (if k + 1 < r.s then r.copy (r.D (k+2)) else ⊥) ⊔
      (r.E ⊓ if k < r.s then r.copy (r.D (k+1)) else ⊥) =
      if k + 1 ≤ r.s then r.copy (r.D (k+1)) else ⊥
    rw [inf_eq_right.2 (by split_ifs; exacts [hE _, bot_le])]
    split_ifs <;> first
      | omega
      | exact sup_eq_right.2 (AddSubgroup.prod_mono (hD _) le_rfl)
      | simp

/-- Lemma 16.1 (`lem:slot`), second term of V. Adjust N on the
second copy and O on the first using a single element of the graph. -/
theorem v_two : r.Z 2 ⊔ r.graph = r.full.prod ⊤ := by
  apply le_antisymm
  · refine sup_le (AddSubgroup.prod_mono
      (AddSubgroup.map_mono (AddSubgroup.prod_mono le_rfl le_top)) le_top) ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, -⟩, rfl⟩
    obtain rfl : x = 0 := hx
    exact ⟨(add_mem (zero_mem _) ⟨(0, y), ⟨trivial, trivial⟩, rfl⟩ : 0 + r.f y ∈ r.full), trivial⟩
  · rintro ⟨_, c1, x1, n1, o1⟩ ⟨⟨⟨q, c0, x0, n0, o0⟩, -, rfl⟩, -⟩
    refine AddSubgroup.mem_sup.2 ⟨(r.inc (q, c0, x0, n0, o0) - r.f (0, 0, n1, o0),
      (c1, x1, n1, o1) - (0, 0, n1, o0)), ?_, (r.f (0, 0, n1, o0), (0, 0, n1, o0)),
      ⟨(0, (0, 0, n1, o0)), ⟨zero_mem _, trivial⟩, by simp [shear]⟩, by simp⟩
    simp [Z, f, ← map_sub, S, free, cxo, mem_present, AddSubgroup.mem_prod]

/-- Lemma 16.1 (`lem:slot`), third term of V. The intersection
restricts the graph to CX, and f(C) lies in U⁺. -/
theorem v_three : r.Z 3 ⊔ (r.graph ⊓ r.Z 2) = r.pair r.plus r.cx := by
  have hf : ∀ y ∈ r.c, r.f y ∈ r.plus := fun y hy => ⟨(0, y), ⟨trivial, hy⟩, rfl⟩
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      exact r.mem_pair.2 ⟨sub_mem ha (hf b hb), AddSubgroup.prod_mono le_rfl bot_le hb⟩
    · rintro _ ⟨⟨⟨x, c0, x0, n0, o0⟩, ⟨hx, -⟩, rfl⟩, ha, hb⟩
      obtain rfl : x = 0 := hx
      obtain rfl : n0 = 0 := hb.2.2.1
      simp [shear, f, mem_present, S, free, AddSubgroup.mem_prod] at ha
      subst ha
      exact ⟨(0, (c0, x0, 0, 0)), ⟨zero_mem _, by simp [cx, AddSubgroup.mem_prod]⟩, rfl⟩
  · rintro ⟨a, c0, x0, n0, o0⟩ h
    obtain ⟨h1, -, -, hno⟩ := r.mem_pair.1 h
    obtain ⟨rfl, rfl⟩ : n0 = 0 ∧ o0 = 0 := Prod.mk_eq_zero.1 hno
    have e : r.f (c0, x0, 0, 0) = r.f (c0, 0, 0, 0) + r.f (0, x0, 0, 0) := by
      rw [← map_add]; simp
    refine AddSubgroup.mem_sup.2 ⟨(a - r.f (0, x0, 0, 0), (c0, 0, 0, 0)), ⟨?_, ?_⟩,
      (r.f (0, x0, 0, 0), (0, x0, 0, 0)),
      ⟨⟨(0, (0, x0, 0, 0)), ⟨zero_mem _, trivial⟩, by simp [shear]⟩, ?_, ?_⟩, by simp⟩
    · show a - r.f (0, x0, 0, 0) ∈ r.plus
      convert add_mem h1 (hf (c0, 0, 0, 0) (by simp [c, AddSubgroup.mem_prod])) using 1
      rw [e]
      abel
    · simp [c, AddSubgroup.mem_prod]
    · exact ⟨(0, (0, x0, 0, 0)), ⟨trivial, by simp [free, AddSubgroup.mem_prod]⟩, rfl⟩
    · simp [cxo, AddSubgroup.mem_prod]

/-- Lemma 16.1 (`lem:slot`), last graph. The graph meets Z₃ along
its C subgroup. Its intersection with every later term is zero.
Include j = 0 and the case of a single interval. -/
theorem v_tail (j : ℕ) : r.Z (j+4) ⊔ (r.graph ⊓ r.Z (j+3)) = r.V (j+4) := by
  match j with
  | 0 =>
    have hf : ∀ y ∈ r.c, r.f y ∈ r.plus := fun y hy => ⟨(0, y), ⟨trivial, hy⟩, rfl⟩
    show (if 0 ≤ r.s then r.copy (r.D 0) else ⊥) ⊔ (r.graph ⊓ r.plus.prod r.c) =
      r.pair (r.D 0) r.c
    rw [if_pos (Nat.zero_le _)]
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rintro ⟨a, b⟩ ⟨ha, hb⟩
        obtain rfl : b = 0 := hb
        exact r.mem_pair.2 ⟨by simpa using ha, zero_mem _⟩
      · rintro _ ⟨⟨⟨x, y⟩, ⟨hx, -⟩, rfl⟩, -, hy⟩
        obtain rfl : x = 0 := hx
        exact ⟨(0, y), ⟨zero_mem _, hy⟩, rfl⟩
    · rintro ⟨a, b⟩ h
      obtain ⟨h1, h2⟩ := r.mem_pair.1 h
      exact AddSubgroup.mem_sup.2 ⟨(a - r.f b, 0), ⟨h1, zero_mem _⟩, (r.f b, b),
        ⟨⟨(0, b), ⟨zero_mem _, trivial⟩, by simp [shear]⟩, hf b h2, h2⟩, by simp⟩
  | k+1 =>
    have hg : ∀ X, r.graph ⊓ r.copy X = ⊥ := by
      refine fun X => eq_bot_iff.2 ?_
      rintro _ ⟨⟨⟨x, y⟩, ⟨hx, -⟩, rfl⟩, -, hy⟩
      obtain rfl : x = 0 := hx
      obtain rfl : y = 0 := hy
      simp [shear]
    show (if k + 1 ≤ r.s then r.copy (r.D (k+1)) else ⊥) ⊔
      (r.graph ⊓ if k ≤ r.s then r.copy (r.D k) else ⊥) =
      if k < r.s then r.copy (r.D (k+1)) else ⊥
    have hg' : (r.graph ⊓ if k ≤ r.s then r.copy (r.D k) else ⊥) = ⊥ := by
      split_ifs
      exacts [hg _, inf_bot_eq _]
    rw [hg', sup_bot_eq]
    split_ifs <;> first | rfl | omega

theorem push_graph : push r.graph r.Z = r.V := by
  funext i
  match i with
  | 0 => rfl
  | 1 => simp [push, Z, V]
  | 2 => simpa only [push, Z, V, inf_top_eq] using r.v_two
  | 3 => exact r.v_three
  | j+4 => exact r.v_tail j

/-- Lemma 16.1 (`lem:slot`) with the required order of operations. -/
theorem slot : push r.graph (push r.E (push r.H r.F)) = r.V := by
  rw [r.push_H, r.push_E, r.push_graph]

end Registers

end
end SectionConjecture.LogBound.Flags
