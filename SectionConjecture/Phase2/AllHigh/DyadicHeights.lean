import SectionConjecture.Phase2.AllHigh.Tangent
import SectionConjecture.Phase2.NeronTatePairing
import SectionConjecture.Phase2.HighScales
import SectionConjecture.Standard.AmpleDomination

/-!
# Heights and tangent spaces under scaling

For the application of Dill's inequality in §4 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026), symmetrize a Weil height by adding its value at the inverse.
The theorem of the cube controls its error under iterated doubling. Scaling the columns
of the differential by positive numbers preserves injectivity on a product tangent space.
-/

open SAV CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.Phase2.AllHigh

open AV

section

variable {k : Type} [Field k] [Algebra k ℂ] {G : AbVar k}

/-- Factorwise scaling on the domain of a Lie matrix, as in the composition
`f ∘ [v]` in §4 of *The Abelian Zilber–Pink Conjecture* (24 September 2026). -/
noncomputable def scaleColumns {s : ℕ} (r : Fin s → ℝ) :
    (Fin s → LieC G) →ₗ[ℂ] (Fin s → LieC G) :=
  LinearMap.pi fun j => (r j : ℂ) • LinearMap.proj j

/-- Column scalings in `[1, 2]` preserve the product tangent injectivity in
§3 (`eq:tangent-integral`) and §4 (`thm:all-high`) of *The Abelian Zilber–Pink
Conjecture* (24 September 2026). The same smooth point witnesses injectivity. -/
theorem TangentInjective.scaleColumns {s : ℕ} {Z : Fin s → Set G.sch.left}
    {g : (Fin s → LieC G) →ₗ[ℂ] (Fin s → LieC G)} (hg : TangentInjective Z g)
    (r : Fin s → ℝ) (hr : ∀ j, 1 ≤ r j ∧ r j ≤ 2) :
    TangentInjective Z (g.comp (scaleColumns r)) := by
  obtain ⟨z, hz, hinj⟩ := hg
  refine ⟨z, hz, fun v hv hgv => ?_⟩
  have he := hinj (AllHigh.scaleColumns r v)
    (fun j => (tangentSpaceAt (Z j) (z j)).smul_mem _ (hv j)) hgv
  funext j
  have hj : (r j : ℂ) • v j = 0 := congrFun he j
  have hne : (r j : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans_le (hr j).1).ne'
  exact (smul_eq_zero.mp hj).resolve_left hne

end

/-- The sum of the Weil heights at a point and its inverse. -/
noncomputable def symHeight {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {τ : Type} [Finite τ] (t : τ → G.sch.left.Raw) (x : G.Point k) : ℝ :=
  weilHeight t x + weilHeight t (-x)

/-- The symmetrized height obeys the quadratic lower bound under dyadic multipliers
with a fixed error coefficient (§4, `eq:high-height-comparison`, of
*The Abelian Zilber–Pink Conjecture*). -/
theorem exists_dyadic_height_error {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G : AbVar k} {τ : Type} [Finite τ] {M : G.sch.left.Line} {t : τ → G.sch.left.Raw}
    (ht : M.Generates t) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : G.Point k) (e : ℕ),
      ((2 ^ e : ℕ) : ℝ) ^ 2 * symHeight t x ≤
        symHeight t ((2 ^ e : ℕ) • x) + B * ((2 ^ e : ℕ) : ℝ) ^ 2 := by
  obtain ⟨C, hC⟩ := Phase2.exists_abs_two_nsmul_le_k ht
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  let B : ℝ := 2 * C / 3
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hdbl (y : G.Point k) : 4 * symHeight t y ≤ symHeight t (2 • y) + 3 * B := by
    have hp := (abs_le.mp (hC y)).1
    have hn := (abs_le.mp (hC (-y))).1
    rw [smul_neg, neg_neg] at hn
    dsimp [symHeight, B]
    linarith only [hp, hn]
  have hIter (x : G.Point k) (e : ℕ) :
      ((2 ^ e : ℕ) : ℝ) ^ 2 * symHeight t x ≤
        symHeight t ((2 ^ e : ℕ) • x) + B * (((2 ^ e : ℕ) : ℝ) ^ 2 - 1) := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [TateLimit.two_pow_succ_nsmul, show (2 ^ (e + 1) : ℕ) = 2 ^ e * 2 from pow_succ _ _,
        Nat.cast_mul, Nat.cast_ofNat, mul_pow]
      have hi := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [hi, hdbl ((2 ^ e : ℕ) • x)]
  exact ⟨B, hB, fun x e => (hIter x e).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hB))⟩

variable {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]

private theorem affine_le_one_add {a b x : ℝ} (hx : 0 ≤ x) :
    a * x + b ≤ (|a| + |b|) * (1 + x) := calc
  a * x + b ≤ |a| * x + |b| :=
    add_le_add (mul_le_mul_of_nonneg_right (le_abs_self a) hx) (le_abs_self b)
  _ ≤ (|a| + |b|) * (1 + x) := by
    nlinarith only [abs_nonneg a, mul_nonneg (abs_nonneg b) hx]

/-- The projective embedding in the height inequality may be chosen independently of the
height norm. Compare its Weil height to the one in `IsHeightNorm` in both directions
using ampleness (§4, `eq:high-height-comparison`). -/
theorem exists_height_comparison {G : AbVar k} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {h : G.Point k →+ V} (hh : IsHeightNorm h) {τ : Type} [Finite τ]
    {M : G.sch.left.Line} {t : τ → G.sch.left.Raw} (ht : M.Generates t)
    (hi : IsImmersion (prod.lift G.sch.hom ht.hom)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : G.Point k, ‖h x‖ ^ 2 ≤ c * (1 + weilHeight t x) ∧
      weilHeight t x ≤ c * (1 + ‖h x‖ ^ 2) := by
  obtain ⟨σ, _, L, s, hs, hs', d, hd, hx⟩ := hh
  obtain ⟨a, b, hab⟩ := Standard.exists_weilHeight_le_mul ht hi hs
  obtain ⟨p, q, hpq⟩ := Standard.exists_weilHeight_le_mul hs hs' ht
  let c := max (|d * a| + |d * (1 + b)|) (|(|p| * d)| + |(|p| * d + q)|)
  refine ⟨1 + c, by unfold c; positivity, fun x ↦ ⟨?_, ?_⟩⟩
  · have hn := weilHeight_nonneg t x
    calc
      ‖h x‖ ^ 2 ≤ d * (1 + weilHeight s x) := (hx x).1
      _ ≤ d * (1 + (a * weilHeight t x + b)) := by gcongr; exact hab x
      _ = d * a * weilHeight t x + d * (1 + b) := by ring
      _ ≤ (|d * a| + |d * (1 + b)|) * (1 + weilHeight t x) := affine_le_one_add hn
      _ ≤ (1 + c) * (1 + weilHeight t x) :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one))
          (by positivity)
  · calc
      weilHeight t x ≤ p * weilHeight s x + q := hpq x
      _ ≤ |p| * (d * (1 + ‖h x‖ ^ 2)) + q :=
        add_le_add_left (mul_le_mul (le_abs_self _) (hx x).2 (weilHeight_nonneg s x)
          (abs_nonneg p)) _
      _ = |p| * d * ‖h x‖ ^ 2 + (|p| * d + q) := by ring
      _ ≤ (|(|p| * d)| + |(|p| * d + q)|) * (1 + ‖h x‖ ^ 2) := affine_le_one_add (sq_nonneg _)
      _ ≤ (1 + c) * (1 + ‖h x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one))
          (by positivity)

end SectionConjecture.Phase2.AllHigh
