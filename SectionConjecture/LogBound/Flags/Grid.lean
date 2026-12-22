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
  intro f g hfg
  obtain ⟨c, hc, hcfg⟩ := a.independent (fun i => s.rest (f i)) (fun i => s.rest (g i))
    fun i hi => ⟨s.mem _ (hfg i (by omega)).1, s.mem _ (hfg i (by omega)).2⟩
  obtain ⟨b, hb, hu, hv, hr⟩ := s.recombine (f n) (hfg n (Nat.lt_succ_self n)).1 (g n)
    (hfg n (Nat.lt_succ_self n)).2 c hc
  refine ⟨b, hb, fun i hi => ?_⟩
  unfold append
  split_ifs with hin
  · subst hin
    exact ⟨hu, hv⟩
  · rw [hr]
    exact hcfg i (by omega)

/-- Lemma 15.1 (`lem:convolution`), the rectangular restriction at
the next level. For j ≤ n use `Step.low` and `Step.cancel`. For
j = n+1 both conditions are automatic. -/
theorem both_append (h : Monotone K) (x : X) (hx : x ∈ K (n+1))
    (y : X) (hy : y ∈ K (n+1)) (j : ℕ) (hj : j ≤ n+1) :
    x - y ∈ K j ↔ Same (n+1) (append n s.rest s.u a.u) j x y ∧
      Same (n+1) (append n s.rest s.v a.v) j x y := by
  have key : ∀ (z : X → X) (w : ℕ → X → X), j ≤ n →
      (Same (n+1) (append n s.rest z w) j x y ↔
        z x = z y ∧ Same n w j (s.rest x) (s.rest y)) := by
    intro z w hjn
    constructor
    · intro H
      refine ⟨by simpa [append] using H n hjn (Nat.lt_succ_self n), fun i hi hi' => ?_⟩
      simpa [append, hi'.ne] using H i hi (by omega)
    · rintro ⟨H1, H2⟩ i hi hi'
      unfold append
      split_ifs with hin
      · subst hin
        exact H1
      · exact H2 i hi (by omega)
  rcases Nat.lt_or_ge n j with hj' | hjn
  · obtain rfl : j = n + 1 := by omega
    exact iff_of_true ((K (n+1)).sub_mem hx hy)
      ⟨fun i hi hi' => by omega, fun i hi hi' => by omega⟩
  rw [key _ _ hjn, key _ _ hjn]
  have hjK : K j ≤ K n := h hjn
  constructor
  · intro hxy
    obtain ⟨hu, hv⟩ := (s.low x hx y hy).1 (hjK hxy)
    have hr := (a.both _ (s.mem x hx) _ (s.mem y hy) j hjn).1
      (by rwa [← s.cancel x hx y hy hu hv])
    exact ⟨⟨hu, hr.1⟩, hv, hr.2⟩
  · rintro ⟨⟨hu, hr1⟩, hv, hr2⟩
    rw [s.cancel x hx y hy hu hv]
    exact (a.both _ (s.mem x hx) _ (s.mem y hy) j hjn).2 ⟨hr1, hr2⟩

/-- Lemma 15.1 (`lem:convolution`), the second row. For j ≤ n
use `Step.high` and `Step.cancel_mod`. After agreement of the last
v digit, membership in M + Kⱼ can be checked on the residuals. -/
theorem second_append (h : Monotone K) (x : X) (hx : x ∈ K (n+1))
    (y : X) (hy : y ∈ K (n+1)) (j : ℕ) (hj : j ≤ n+1) :
    x - y ∈ M ⊔ K j ↔ Same (n+1) (append n s.rest s.v a.v) j x y := by
  have key : ∀ (z : X → X) (w : ℕ → X → X), j ≤ n →
      (Same (n+1) (append n s.rest z w) j x y ↔
        z x = z y ∧ Same n w j (s.rest x) (s.rest y)) := by
    intro z w hjn
    constructor
    · intro H
      refine ⟨by simpa [append] using H n hjn (Nat.lt_succ_self n), fun i hi hi' => ?_⟩
      simpa [append, hi'.ne] using H i hi (by omega)
    · rintro ⟨H1, H2⟩ i hi hi'
      unfold append
      split_ifs with hin
      · subst hin
        exact H1
      · exact H2 i hi (by omega)
  rcases Nat.lt_or_ge n j with hj' | hjn
  · obtain rfl : j = n + 1 := by omega
    exact iff_of_true (le_sup_right (a := M) ((K (n+1)).sub_mem hx hy))
      fun i hi hi' => by omega
  rw [key _ _ hjn]
  have hjK : M ⊔ K j ≤ M ⊔ K n := sup_le_sup_left (h hjn) M
  constructor
  · intro hxy
    have hv := (s.high x hx y hy).1 (hjK hxy)
    refine ⟨hv, (a.second _ (s.mem x hx) _ (s.mem y hy) j hjn).1 ?_⟩
    have hm := s.cancel_mod x hx y hy hv
    convert (M ⊔ K j).sub_mem hxy (le_sup_left (b := K j) hm) using 1
    abel
  · rintro ⟨hv, hr⟩
    have hm := s.cancel_mod x hx y hy hv
    have hr' := (a.second _ (s.mem x hx) _ (s.mem y hy) j hjn).2 hr
    convert (M ⊔ K j).add_mem (le_sup_left (b := K j) hm) hr' using 1
    abel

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
