import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Site
import SectionConjecture.LogBound.Hubs.Operator

/-!
# Two sites and the cost of moving a hub

Lemma 23.4 (`thm:actual`), the two-point identity law. This
uses the block decomposition of the diagonal as in OpenAI/math,
`PadicSchanuel/Lattices/TensorNormBounds.lean`, `diag_pair`,
here for an arbitrary ultrametric field including the completed
algebraic closure of the local field.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.ThermalPrice PadicSchanuel.LocalWeights
open Tensor Tensor.Flat UltrametricAbsoluteValue
open scoped Matrix

open Schanuel.Presentation

variable {θ : ℝ} {F : Type} [Field F] [UltrametricAbsoluteValue F]
  {D X : Type} [Fintype D] [Nonempty D] [DecidableEq D] [Fintype X] [Nonempty X]

/-- The cost of sending an identity of size `D` from one site
to another. At coincident sites use the pure kernel law. -/
theorem price_link (P : NonarchimedeanPrice F θ) (a b : Plane) :
    P.ρ ((Layout.atom a D).prod (.atom b D)) (vec (1 : Matrix D D F)) =
      Real.exp (dist a b * Real.log (Fintype.card D)) := by
  classical
  by_cases he : a = b
  · subst b
    rw [dist_self, zero_mul, Real.exp_zero, price_one]
  have hd := dist_pos.mpr he
  let L := (Layout.atom a D).prod (.atom b D)
  let e (i : D) : D × D → F := Pi.single (i,i) 1
  have hn {i z} (h : e i z ≠ 0) : z = (i,i) := by
    by_contra hf
    simp [e, hf] at h
  have hb : RespectsBlockDecomposition {a, b} L e := by
    intro r hr i j x y h hx hy
    obtain rfl := hn hx
    obtain rfl := hn hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact h.1 rfl
    · exact h.2 rfl
  have hs : L.supp ⊆ (↑({a,b} : Finset Plane) : Set Plane) := by
    push_cast
    intro z hz
    rcases Layout.supp_prod _ _ hz with h | h
    · exact .inl (Layout.supp_atom _ _ h)
    · exact .inr (Layout.supp_atom _ _ h)
  have hh := P.direct hb (by simp) hs (by rwa [Cap.width_pair])
  have hu : ∑ i, e i = vec (1 : Matrix D D F) := by
    ext ⟨j,k⟩
    simp [vec, Matrix.one_apply, e, Pi.single_apply, ite_and, eq_comm]
  rw [hu, Cap.width_pair] at hh
  have hi : P.ρ L (vec (1 : Matrix D D F)) ^ (dist a b)⁻¹ = (Fintype.card D : ℝ) := by
    simpa [e, P.single] using hh
  have hp : (0 : ℝ) < Fintype.card D := by positivity
  rw [mul_comm, Real.exp_mul, Real.exp_log hp, ← hi, Real.rpow_inv_rpow (P.nonneg ..) hd.ne']
omit [UltrametricAbsoluteValue F] [Nonempty X] in
/-- Nonvanishing follows from the right inverse, including in
dimension one. The row dimension is assumed nonzero. -/
theorem vec_ne_zero_of_inverse {T : Matrix D X F} {R : Matrix X D F} (h : T * R = 1) :
    vec T ≠ 0 := by
  intro hv
  have he : T = 0 := by
    ext i j
    exact congrFun hv (i,j)
  rw [he, Matrix.zero_mul] at h
  exact zero_ne_one h

variable (P : NonarchimedeanPrice F θ) (s : Side) (A : Layout Plane X)

/-- The normalized value at a finite hub position in §23.7. -/
def normalized (T : Matrix D X F) (h : ℝ) :=
  P.log ((Layout.atom (s.hub h) D).prod A) (vec T) - h * Real.log (Fintype.card D)

omit [DecidableEq D] in
/-- Recover the price before the hub shift. -/
theorem price_eq_exp {T : Matrix D X F} (ht : vec T ≠ 0) (h : ℝ) :
    P.ρ ((Layout.atom (s.hub h) D).prod A) (vec T) =
      Real.exp (normalized P s A T h + h * Real.log (Fintype.card D)) := by
  rw [normalized, sub_add_cancel, P.exp_log _ ht]

/-- The normalized value cannot increase as the hub recedes.
Use the identity as a kernel between two locations of the hub. -/
theorem normalized_antitone {T : Matrix D X F} (ht : vec T ≠ 0) :
    Antitone (normalized P s A T) := by
  intro a b hab
  have hh := price_mul P (.atom (s.hub b) D) (.atom (s.hub a) D) A (1 : Matrix D D F) T
  rw [Matrix.one_mul, price_link, Side.dist_hub, abs_of_nonneg (sub_nonneg.mpr hab),
    price_eq_exp P s A ht, price_eq_exp P s A ht, ← Real.exp_add, Real.exp_le_exp] at hh
  linarith only [hh]
omit [DecidableEq D] in
/-- On a fixed layout an entrywise bound gives a uniform bound on
log price. No control of the constants as the row varies is needed. -/
theorem fixed_bound (L : Layout Plane D) (B : ℝ) :
    ∃ c : ℝ, ∀ T : Matrix D X F, EntrywiseNormBound T B →
      P.ρ (L.prod A) (vec T) ≤ Real.exp c := by
  classical
  let w := insert 0 (L.prod A).finite_supp.toFinset
  have hw : (L.prod A).supp ⊆ w := by
    intro i hi
    simp [w, hi]
  let K := (Fintype.card (D × X) : ℝ) ^ width w * B ^ θ
  refine ⟨K, fun T ht => ?_⟩
  calc
    _ ≤ _ := P.crude (Finset.insert_nonempty ..) hw (vec T)
    _ ≤ K := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (vectorSupNorm_nonneg _) ht.le P.tpos.le) (by positivity)
    _ ≤ _ := le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)

/-- Uniform two-sided bounds when both the matrix and some right
inverse have bounded entries. Contract at the origin on either
side of the identity linking the hub to the origin. -/
theorem normalized_bounds (B : ℝ) :
    ∃ C : ℝ, ∀ (T : Matrix D X F) (R : Matrix X D F),
      EntrywiseNormBound T B → EntrywiseNormBound R B → T * R = 1 →
      ∀ h, 0 ≤ h → normalized P s A T h ∈ Set.Icc (-C) C := by
  let O := Layout.atom (s.hub 0) D
  obtain ⟨c₁, h₁⟩ := fixed_bound P A O B
  obtain ⟨c₂, h₂⟩ := fixed_bound P O A B
  refine ⟨max c₁ c₂, ?_⟩
  intro T R hn hr hi h hh
  have ht := vec_ne_zero_of_inverse hi
  constructor
  · have hu := (price_mul P (.atom (s.hub h) D) A O T R).trans
      (mul_le_mul_of_nonneg_left (h₂ R hr) (P.nonneg ..))
    unfold O at hu
    rw [hi, price_link, Side.dist_hub, sub_zero, abs_of_nonneg hh, price_eq_exp P s A ht,
      ← Real.exp_add, Real.exp_le_exp] at hu
    exact (neg_le_neg (le_max_right c₁ c₂)).trans (by linarith only [hu])
  · refine (normalized_antitone P s A ht hh).trans (le_trans ?_ (le_max_left ..))
    have hu := h₁ T hn
    unfold O at hu
    rwa [price_eq_exp P s A ht, zero_mul, add_zero, Real.exp_le_exp] at hu

end
end SectionConjecture.LogBound.Hubs
