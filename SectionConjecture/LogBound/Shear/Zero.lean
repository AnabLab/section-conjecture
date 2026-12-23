import SectionConjecture.LogBound.Shear.Reading

/-!
# The trivial side of a copy or graph

The zero subgroup has zero mass before taking any limit. This
supplies the normalization for the readings of E and Λ in §16.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology

namespace SectionConjecture.LogBound.Shear

noncomputable section

open Ranks
open Register (wire sub inc amount)

variable {A B : ℕ → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]

variable [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)]
variable {u v : ℕ → ℕ} {c : ℕ}
open Active Active.Stage

/-- The wire of a trivial restriction has one label. -/
theorem empty_mass (A : ℕ → Type) [∀ j, AddCommGroup (A j)] [∀ j, Alphabet (A j)] :
    ∀ᵂ M, ∀ (i : ★ ℕ) (ρ : ★ ℝ), (sub (⊥ : Restrictions A) i).mass ρ = 0 := by
  eventually M =>
  intro i ρ
  have h : (sub (⊥ : Restrictions A) i).cost = 0 := by
    unfold Wire.cost sub
    transfer +merge
    change width (⊥ : AddSubgroup (A i)) = 0
    simp [width]
  rw [Wire.mass, zoom_zero_iff, h, zero_div]
  exact Tiny.zero

variable {U : Filter (Stage u v c)} (hU : Tendsto Stage.world U World.good)

include hU in
/-- Zero at each good stage, uniformly in the ensemble. -/
theorem reading_bot (E : Register.Ensemble A u v c) :
    ∀ᶠ q in U, Register.reading E ⊥ q = 0 := by
  filter_upwards [hU.eventually (empty_mass A)] with q hm
  let : World := q.world
  have h (x : Register.Family A u v c) : Register.Single.reading x ⊥ q = 0 := by
    have hz : amount (x q).point ⊥ = 0 :=
      le_antisymm ((size_le _).trans_eq (hm q.i _)) (size_nonneg _)
    exact (congrArg st hz).trans st_zero
  simp only [Register.reading, h, Register.mean_const]

omit [∀ j, Alphabet (A j)] in
theorem paired_bot (A : ℕ → Type) [∀ j, AddCommGroup (A j)] :
    Register.paired (⊥ : Restrictions A) = ⊥ := by
  funext j
  ext x
  simp [Register.paired, Prod.ext_iff]

include hU in
theorem limit_bot (E : Register.Ensemble (twice A) u v c) :
    Tendsto (Register.reading E (Register.paired (⊥ : Restrictions A))) U (𝓝 0) := by
  rw [paired_bot]
  exact tendsto_const_nhds.congr' ((reading_bot hU E).mono fun _ h => h.symm)

omit [∀ j, Alphabet (A j)] [∀ j, Alphabet (B j)] in
/-- A test without a shear. -/
theorem test_zero (S : Restrictions A) (T : Restrictions B) :
    test 0 S T = fun j => (S j).prod (T j) := by
  funext j
  have h : move (0 : B j →+ A j) = AddMonoidHom.id _ := by
    ext x <;> simp [move]
  simp [test, mixed, h]

end
end SectionConjecture.LogBound.Shear
