import SectionConjecture.LogBound.Kummer.Square

/-!
# A linear loss in the exponent for the matrix estimate (11.4)

For a submodule containing all multiples of 2^n, control of the powers
of h² gives control of the powers of h with cost at most 3 times the
rank. This applies to the stabilizer of a torsion subgroup at any
finite level. Neither the rank nor the cost depends on n.
-/

open Module

namespace SectionConjecture.LogBound.Kummer.Square

noncomputable section

variable {R B : Type} [CommRing R] [Ring B] [Algebra R B]
  (N : Submodule R B)

/-- Membership with a specified loss in powers of two. -/
def Cost (b : ℕ) (X : B) : Prop := (2 ^ b : ℕ) • X ∈ N

variable {N} {b c : ℕ} {X Y : B}

lemma Cost.add (hx : Cost N b X) (hy : Cost N b Y) : Cost N b (X + Y) := by
  unfold Cost
  rw [smul_add]
  exact N.add_mem hx hy

lemma Cost.sub (hx : Cost N b X) (hy : Cost N b Y) : Cost N b (X - Y) := by
  unfold Cost
  rw [smul_sub]
  exact N.sub_mem hx hy

lemma Cost.smul (hx : Cost N b X) (a : R) : Cost N b (a • X) := by
  unfold Cost
  rw [smul_comm]
  exact N.smul_mem a hx

lemma Cost.nsmul (hx : Cost N b X) (a : ℕ) : Cost N b (a • X) := by
  unfold Cost
  rw [smul_comm]
  exact N.smul_of_tower_mem a hx

lemma Cost.mono (hx : Cost N b X) (h : b ≤ c) : Cost N c X := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold Cost
  rw [add_comm, pow_add, mul_smul]
  exact N.smul_of_tower_mem _ hx

lemma cost_of_span {S : Set B} (hs : ∀ x ∈ S, Cost N b x)
    (h : X ∈ Submodule.span R S) : Cost N b X := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hs _ hx
  | zero => simp [Cost]
  | add _ _ _ _ h1 h2 => exact h1.add h2
  | smul a _ _ hx => exact hx.smul a

lemma cost_sub_one_pow (h : ∀ k : ℕ, Cost N b (X ^ k)) (i j : ℕ) :
    Cost N b ((X - 1) ^ i * X ^ j) := by
  induction i generalizing j with
  | zero => simpa using h j
  | succ i ih =>
    rw [pow_succ, mul_assoc, sub_mul, one_mul, mul_sub, ← pow_succ']
    exact (ih (j + 1)).sub (ih j)

variable {V : Type} [AddCommGroup V] [Module R V]
  [Module.Free R V] [Module.Finite R V] [Nontrivial R]
  {U : Submodule R (Module.End R V)} {g : Module.End R V} {n : ℕ}

lemma cost_unscale {Y W : Module.End R V}
    (h : ∀ k : ℕ, Cost U b (g ^ k)) (hg : g - 1 = (8 : ℕ) • Y)
    (hw : W ∈ Algebra.adjoin R ({Y} : Set _)) :
    Cost U (b + 3 * finrank R V) W := by
  refine cost_of_span ?_ (powers hw)
  rintro _ ⟨i, rfl⟩
  have hx := cost_sub_one_pow h i 0
  rw [pow_zero, mul_one, hg, smul_pow] at hx
  apply Cost.mono (b := b + 3 * i.val) _ (Nat.add_le_add_left (Nat.mul_le_mul_left 3 i.isLt.le) b)
  unfold Cost
  rw [pow_add, pow_mul, mul_smul]
  exact hx

theorem cost_root (hn : ∀ Z, Cost U n Z) (hnr : Near g)
    (h : ∀ k : ℕ, Cost U b ((g ^ 2) ^ k)) :
    Cost U (b + 3 * finrank R V) g := by
  have ho : Cost U b 1 := by simpa using h 0
  obtain ⟨X, rfl⟩ := hnr
  obtain ⟨W, hw, Z, he⟩ := approximate R X n
  have hW := cost_unscale h (square_eq X) hw
  have hz : Cost U (b + 3 * finrank R V) (X - W) := by
    rw [he]
    exact U.smul_of_tower_mem _ (hn Z)
  have hx := hz.add hW
  rw [sub_add_cancel] at hx
  exact (ho.mono (Nat.le_add_right ..)).add (hx.nsmul _)


/-- The cost is linear in the logarithm t of the power taken. -/
theorem cost_dyadic (hn : ∀ Z, Cost U n Z) (hg : Near g) (t : ℕ)
    (h : ∀ k : ℕ, (g ^ (2 ^ t)) ^ k ∈ U) (k : ℕ) :
    Cost U (t * (3 * finrank R V)) (g ^ k) := by
  induction t generalizing g k with
  | zero => simpa [Cost] using h k
  | succ t ih =>
    rw [Nat.succ_mul]
    refine cost_root hn (hg.pow k) (fun j => ?_)
    rw [← pow_mul g k 2, Nat.mul_comm k 2, pow_mul, ← pow_mul]
    apply ih (hg.pow 2)
    intro a
    rw [← pow_mul g 2 (2 ^ t), ← pow_succ']
    exact h a

end
end SectionConjecture.LogBound.Kummer.Square
