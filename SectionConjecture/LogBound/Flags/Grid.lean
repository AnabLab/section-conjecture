import SectionConjecture.LogBound.Flags.Step

/-!
# Simultaneous set coordinates for two filtrations

A chart of depth n concerns only the first n positions of the infinite
list. It is defined on K n. The coordinate functions have arbitrary
extensions outside that subgroup, never used in the recursion.
-/

namespace SectionConjecture.LogBound.Flags

noncomputable section

variable {X : Type} [AddCommGroup X] {M : AddSubgroup X} {K : ℕ → AddSubgroup X}
  {n : ℕ}

/-- Equality of the coordinates from j up to the end of a list. -/
def Same (n : ℕ) (u : ℕ → X → X) (j : ℕ) (x y : X) : Prop :=
  ∀ i, j ≤ i → i < n → u i x = u i y

/-- Each digit can be prescribed separately by taking its value at
an arbitrary element of the domain. -/
def Independent (S : AddSubgroup X) (n : ℕ) (u v : ℕ → X → X) : Prop :=
  ∀ f g : ℕ → X, (∀ i < n, f i ∈ S ∧ g i ∈ S) →
    ∃ a ∈ S, ∀ i < n, u i a = u i (f i) ∧ v i a = v i (g i)

/-- At Kⱼ the two rows distinguish the cosets. Modulo M+Kⱼ only
the v row survives. -/
structure Grid (M : AddSubgroup X) (K : ℕ → AddSubgroup X) (n : ℕ) where
  u : ℕ → X → X
  v : ℕ → X → X
  independent : Independent (K n) n u v
  both : ∀ x ∈ K n, ∀ y ∈ K n, ∀ j ≤ n,
    x - y ∈ K j ↔ Same n u j x y ∧ Same n v j x y
  second : ∀ x ∈ K n, ∀ y ∈ K n, ∀ j ≤ n,
    x - y ∈ M ⊔ K j ↔ Same n v j x y

namespace Grid

variable (a : Grid M K n) (s : Step M (K n) (K (n+1)))

def append (n : ℕ) (rest z : X → X) (u : ℕ → X → X) (i : ℕ) (x : X) : X :=
  if i = n then z x else u i (rest x)

/-- Lemma 15.1 (`lem:convolution`), independence by adding one pair
of digits. Prescribe the first n pairs using the old chart on the
two families of residuals. Then apply `Step.recombine`. -/
theorem independent_append :
    Independent (K (n+1)) (n+1) (append n s.rest s.u a.u) (append n s.rest s.v a.v) := by
  sorry

/-- Lemma 15.1 (`lem:convolution`), the rectangular restriction at
the next level. For j ≤ n use `Step.low` and `Step.cancel`. For
j = n+1 both conditions are automatic. -/
theorem both_append (h : Monotone K) (x : X) (hx : x ∈ K (n+1))
    (y : X) (hy : y ∈ K (n+1)) (j : ℕ) (hj : j ≤ n+1) :
    x - y ∈ K j ↔ Same (n+1) (append n s.rest s.u a.u) j x y ∧
      Same (n+1) (append n s.rest s.v a.v) j x y := by
  sorry

/-- Lemma 15.1 (`lem:convolution`), the second row. For j ≤ n
use `Step.high` and `Step.cancel_mod`. After agreement of the last
v digit, membership in M + Kⱼ can be checked on the residuals. -/
theorem second_append (h : Monotone K) (x : X) (hx : x ∈ K (n+1))
    (y : X) (hy : y ∈ K (n+1)) (j : ℕ) (hj : j ≤ n+1) :
    x - y ∈ M ⊔ K j ↔ Same (n+1) (append n s.rest s.v a.v) j x y := by
  sorry

theorem exists_grid (M : AddSubgroup X) (h : Monotone K) (m : ℕ) :
    Nonempty (Grid M K m) := by
  induction m with
  | zero =>
    refine ⟨⟨fun _ _ => 0, fun _ _ => 0, ?_, ?_, ?_⟩⟩
    · exact fun _ _ _ => ⟨0, (K 0).zero_mem, fun _ _ => ⟨rfl,rfl⟩⟩
    · intro x hx y hy j hj
      obtain rfl : j = 0 := by omega
      exact iff_of_true ((K 0).sub_mem hx hy) ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · intro x hx y hy j hj
      obtain rfl : j = 0 := by omega
      exact iff_of_true ((show K 0 ≤ M ⊔ K 0 from le_sup_right) ((K 0).sub_mem hx hy)) (fun _ _ _ => rfl)
  | succ i ih =>
    obtain ⟨g⟩ := ih
    obtain ⟨t⟩ := step_exists M (h (Nat.le_succ i))
    exact ⟨⟨_, _, g.independent_append t, g.both_append t h, g.second_append t h⟩⟩

end Grid

end
end SectionConjecture.LogBound.Flags
