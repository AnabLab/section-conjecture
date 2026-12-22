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
  sorry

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
  sorry

/-- Lemma 16.1 (`lem:slot`), first term of W. The C,N variables from
the second copy free the pair X,N=−X, while F₁ has full second slot. -/
theorem w_one : r.F 1 ⊔ r.H = r.S.prod ⊤ := by
  sorry

/-- Lemma 16.1 (`lem:slot`), second term of W. In H ∩ F₁,
the constraint on X forces the opposite pair to vanish. Then the
first coordinate forces the second N to vanish too. -/
theorem w_two : r.H ⊓ r.F 1 ≤ r.F 2 := by
  sorry

/-- Lemma 16.1 (`lem:slot`), third term of W. H ∩ F₂ retains only C
on B and ph on Q. For s = 0 use `last` and `start` to see D₀ is the
ph subgroup on Q even though F₃ is zero. -/
theorem w_three : r.F 3 ⊔ (r.H ⊓ r.F 2) = r.pair (r.D 0) r.c := by
  sorry

/-- Lemma 16.1 (`lem:slot`), tail of W. Work separately at j+1 < s,
j+1 = s, and j ≥ s. In the middle case the next level is already in
ph by `last` and in the current level by `down`. -/
theorem w_tail (j : ℕ) : r.F (j+4) ⊔ (r.H ⊓ r.F (j+3)) = r.W (j+4) := by
  sorry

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
  sorry

/-- Lemma 16.1 (`lem:slot`), second term of V. Adjust N on the
second copy and O on the first using a single element of the graph. -/
theorem v_two : r.Z 2 ⊔ r.graph = r.full.prod ⊤ := by
  sorry

/-- Lemma 16.1 (`lem:slot`), third term of V. The intersection
restricts the graph to CX, and f(C) lies in U⁺. -/
theorem v_three : r.Z 3 ⊔ (r.graph ⊓ r.Z 2) = r.pair r.plus r.cx := by
  sorry

/-- Lemma 16.1 (`lem:slot`), last graph. The graph meets Z₃ along
its C subgroup. Its intersection with every later term is zero.
Include j = 0 and the case of a single interval. -/
theorem v_tail (j : ℕ) : r.Z (j+4) ⊔ (r.graph ⊓ r.Z (j+3)) = r.V (j+4) := by
  sorry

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
