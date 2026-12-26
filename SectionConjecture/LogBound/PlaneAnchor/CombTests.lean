import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier
import OAI.NumberTheory.Transcendence.Geo.SA.Tactic
import Mathlib.Analysis.Complex.Basic

/-!
# Semialgebraic parameter space for the meridian tests

Step 2 of the global period estimate in the plan on issue #2721 (C2.5).

A test over a parameter `x` consists of an enumeration `z` of the branch abscissae, a rotation `u`
that separates their real parts uniformly, an extent `R`, a radius `r`, and an enumeration `y` of
the sheets over the common start point `start u R`. We prove that the space of all tests is
semialgebraic (`tests_sa`) and that every parameter has a test (`tests_onto`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb
open OAI.NumberTheory.Transcendence.Geo

variable {X : Type} {n d : ℕ}

/-- All compatible orderings and rotations are retained. -/
abbrev Data (X : Type) (n d : ℕ) :=
  X × (Fin n → ℂ) × ℂ × ℝ × ℝ × (Fin d → ℂ)

/-- The common start point of the meridian tests: the point `-(R + 2) i` in the coordinate
rotated by `u`. -/
def start (u : ℂ) (R : ℝ) : ℂ :=
  star u * (-(↑(R + 2) : ℂ) * Complex.I)

/-- The conditions on a meridian test `(x, z, u, R, r, y)`: `z` enumerates the zeros of
`Δ (x, ·)`, the rotation `u` separates their real parts with constant `c`, `R` is the maximum of `1`
and the `‖z i‖`, `r` is the minimum of `1` and a quarter of the separations, and `y` enumerates the
zeros of `F (x, start u R, ·)`. -/
def tests (n d : ℕ) (c : ℝ) (Δ : X × ℂ → ℂ) (F : X × ℂ × ℂ → ℂ)
    (q : Data X n d) : Prop :=
  let (x, z, u, R, r, y) := q
  let w := fun i => (u * z i).re
  Function.Injective z ∧ (∀ a, Δ (x, a) = 0 ↔ ∃ i, z i = a) ∧
    ‖u‖ = 1 ∧ (∀ i j, c * ‖z i - z j‖ ≤ |w i - w j|) ∧
    1 ≤ R ∧ (∀ i, ‖z i‖ ≤ R) ∧ (R = 1 ∨ ∃ i, R = ‖z i‖) ∧
    0 < r ∧ r ≤ 1 ∧ (∀ i j, i ≠ j → 4 * r ≤ |w i - w j|) ∧
    (r = 1 ∨ ∃ i j, i ≠ j ∧ 4 * r = |w i - w j|) ∧
    Function.Injective y ∧ (∀ a, F (x, start u R, a) = 0 ↔ ∃ i, y i = a)

namespace CombTests

/-- The start point depends semialgebraically on the rotation and the extent. -/
lemma start_sa {Y : Type*} [SACoord Y] {k : Set ℝ} {u : Y → ℂ} {R : Y → ℝ}
    (hu : SA k u) (hR : SA k R) : SA k (fun p => start (u p) (R p)) := by
  have h : SA k (fun p => star (u p)) := hu.conj
  unfold start
  sadef

/-- For a unit rotation, the start point has absolute value `R + 2`. -/
lemma norm_start {u : ℂ} {R : ℝ} (hu : ‖u‖ = 1) (hR : 1 ≤ R) : ‖start u R‖ = R + 2 := by
  rw [start, norm_mul, norm_star, hu, one_mul, norm_mul, norm_neg, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- The maximum of `1` and finitely many real numbers, described by inequalities. -/
lemma exists_extent {ι : Type*} [Finite ι] (f : ι → ℝ) :
    ∃ R, 1 ≤ R ∧ (∀ i, f i ≤ R) ∧ (R = 1 ∨ ∃ i, R = f i) := by
  let g : Option ι → ℝ := fun o => o.elim 1 f
  obtain ⟨m, hm⟩ := Finite.exists_max g
  refine ⟨g m, hm none, fun i => hm (some i), ?_⟩
  cases m with
  | none => exact .inl rfl
  | some i => exact .inr ⟨i, rfl⟩

/-- The minimum of `1` and finitely many positive real numbers divided by `4`, described by
inequalities. -/
lemma exists_radius {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ r, 0 < r ∧ r ≤ 1 ∧ (∀ i, 4 * r ≤ f i) ∧ (r = 1 ∨ ∃ i, 4 * r = f i) := by
  let g : Option ι → ℝ := fun o => o.elim 1 (fun i => f i / 4)
  obtain ⟨m, hm⟩ := Finite.exists_min g
  have hs : ∀ i, g m ≤ f i / 4 := fun i => hm (some i)
  refine ⟨g m, ?_, hm none, fun i => by linarith [hs i], ?_⟩
  · cases m with
    | none => exact one_pos
    | some i => exact div_pos (hf i) four_pos
  · cases m with
    | none => exact .inl rfl
    | some i => exact .inr ⟨i, mul_div_cancel₀ (f i) four_ne_zero⟩

end CombTests

/-- The space of meridian tests is semialgebraic. The proof splits the definition of `tests` along
its connectives and quantifiers, over finite index types and over `ℂ`. -/
theorem tests_sa [SACoord X] [TopologicalSpace X] [SASpace Set.univ X]
    (c : ℝ) {Δ : X × ℂ → ℂ} {F : X × ℂ × ℂ → ℂ}
    (hΔ : SA Set.univ Δ) (hF : SA Set.univ F) :
    SA Set.univ (tests n d c Δ F) := by
  have hs : SA Set.univ (fun q : Data X n d => start q.2.2.1 q.2.2.2.1) :=
    CombTests.start_sa (by sadef) (by sadef)
  unfold tests Function.Injective
  sadef

/-- Every parameter has a meridian test. Choose the branch abscissae, then a separating rotation,
then the extent and the radius as a finite maximum and minimum; the start point has absolute value
`R + 2`, so it is not a branch abscissa, and the sheets over it can be enumerated. -/
theorem tests_onto {c : ℝ} (hc : 0 < c)
    (sep : ∀ z : Fin n → ℂ, ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i j,
      c * ‖z i - z j‖ ≤ |(u * z i).re - (u * z j).re|)
    {Δ : X × ℂ → ℂ} {F : X × ℂ × ℂ → ℂ}
    (roots : ∀ x, ∃ z : Fin n → ℂ, Function.Injective z ∧
      ∀ a, Δ (x, a) = 0 ↔ ∃ i, z i = a)
    (sheets : ∀ x b, Δ (x, b) ≠ 0 → ∃ y : Fin d → ℂ, Function.Injective y ∧
      ∀ a, F (x, b, a) = 0 ↔ ∃ i, y i = a) :
    Function.Surjective (fun q : Subtype (tests n d c Δ F) => q.val.1) := by
  intro x
  obtain ⟨z, hz, hzΔ⟩ := roots x
  obtain ⟨u, hu, hsep⟩ := sep z
  obtain ⟨R, hR, hzR, hR'⟩ := CombTests.exists_extent (fun i => ‖z i‖)
  obtain ⟨r, hr, hr1, hrw, hr'⟩ := CombTests.exists_radius
    (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => |(u * z p.1.1).re - (u * z p.1.2).re|)
    (fun p => (mul_pos hc (norm_pos_iff.2 (sub_ne_zero.2 (hz.ne p.2)))).trans_le (hsep _ _))
  have hb : Δ (x, start u R) ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := (hzΔ _).1 h
    have := hzR i
    rw [hi, CombTests.norm_start hu hR] at this
    linarith
  obtain ⟨y, hy, hyF⟩ := sheets x _ hb
  refine ⟨⟨(x, z, u, R, r, y), hz, hzΔ, hu, hsep, hR, hzR, hR', hr, hr1,
    fun i j hij => hrw ⟨(i, j), hij⟩, ?_, hy, hyF⟩, rfl⟩
  exact hr'.imp_right fun ⟨p, hp⟩ => ⟨p.1.1, p.1.2, p.2, hp⟩

end SectionConjecture.LogBound.PlaneAnchor.Comb
