import SectionConjecture.LogBound.MarkedCharts.MixedBound
import SectionConjecture.LogBound.MarkedCharts.MixedNF

/-!
# The frame functions of §20.1 in all variables, with the bounds (20.1)

The coefficient family of the frame functions of a marked chart in the
variables `(u, σ, z^{1/e})` (`trmark.tex` l.222–256, `eq:series5`): the
markings are the mixed markings (one formal sheet of the level over the
centre, with all its frames), the entries are the frame functions
(`MarkedChart.Entry`), and the coefficients are indexed by the exponents of
`u` and of `z^{1/e}`.

`mixed_bounded` is (20.1): the coefficient of `u^I z^{j/e}` is at most
`exp (B_v + A_v (|I| + j/e))` at every place, with the slope `A` common to
all marked charts over the bottom data, `Σ_v n_v A_v ≪ 1 + h(q) + log |G|`
(`budget_mixedRate`), and the offset `B` light and common to all markings and
entries of one chart. At an odd place where the bottom level is unramified
the slope does not depend on the level (`mixedRate_odd`). The coefficients
have a common pole bound, zero away from the cusp (`mixed_pole`), and lie in
one number field (`mixed_nf`).

The theorems hold for any étale coordinates `U`. Two things are left to the
constructor of the marked charts of the counterexample (#545):
* it must use coordinates adapted to the movement and centres over `σ = 0`
  (`Coords.Adapted`, `Coords.Centred`), so that `u 0` is the independent
  parameter `σ` of `trmark.tex` l.226–231 and the variable `σ` of (20.1) is
  kept;
* the slope charges `log |G|`. At fixed rank `|G| ≤ |GL_d(ℤ/2^{b+1})|` with
  `b = O(1 + log k)`, so `log |G| = O(log k)`; this specialization belongs to
  the constructor.
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds Arith VolumeComparison

namespace MarkedChart

variable {S : Bottom} (M : MarkedChart S) (U : Coords S)

/-- The coefficient of `u^I z^{j/e}` (exponent vector `j`, with `j none` the
power of `z^{1/e}`) of a frame function in a mixed marking. -/
def mixedCoeff (χ : M.MixedMarking U) (x : M.Entry) (j : U.Var → ℤ) : qbar :=
  (χ.1 (M.fn x)).coeff j

/-- The frame function of a mixed marking as a function of `(u − q, z^{1/e})`,
in a complex embedding. -/
def mixedEval (χ : M.MixedMarking U) (σ : qbar →+* ℂ) (p : U.Var → ℂ) (x : M.Entry) : ℂ :=
  Puiseux.eval σ p (χ.1 (M.fn x))

/-- The summed slope: `Σ_v n_v A_v ≤ N (1 + h(q) + log |G|)`, with the
height of the centre measured by finitely many functions and the distances
to the punctures. -/
theorem budget_mixedRate {N : ℝ} (hN : 0 ≤ N) (T : Finset S.A) :
    Emb.Budget (M.mixedRate N T) (N * (pot S.C S.c T M.q + Real.log (Nat.card M.G))) :=
  ((budget_basic S.C S.c T M.q).add (budget_levy Nat.card_pos)).mul hN

/-- The order of the level is the order of the bottom level times a power
of two. -/
theorem card_eq_mul_two_pow : ∃ a : ℕ, Nat.card M.G = Nat.card S.G₀ * 2 ^ a := by
  obtain ⟨r, hr, hk, -⟩ := M.reduces
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hk
  refine ⟨a, ?_⟩
  rw [← ha, mul_comm, ← Subgroup.card_mul_index r.ker, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr hr, Subgroup.card_top]

/-- At a finite place where `2` is a unit, the slope does not depend on the
level, only on the bottom level and the centre. -/
theorem mixedRate_odd (N : ℝ) (T : Finset S.A) {v : Emb qbar} (hv : v.base ≠ none)
    (h2 : v.abv 2 = 1) :
    M.mixedRate N T v =
      N * (start T M.q v + chord S.C S.c M.q v + fee v ((Nat.card S.G₀ : qbar)⁻¹)) := by
  obtain ⟨a, ha⟩ := M.card_eq_mul_two_pow
  have hpos : 0 < Nat.card S.G₀ := Nat.card_pos
  have hlevy : levy v (Nat.card M.G) = levy v (Nat.card S.G₀) := by
    rw [ha, levy_mul v hpos (by positivity), levy_fin (n := 2 ^ a) (by positivity) hv, Nat.cast_pow,
      map_pow, Nat.cast_ofNat, h2, one_pow, Real.log_one, neg_zero, add_zero]
  unfold mixedRate
  rw [← levy, hlevy, levy]

/-- **Pole bound.** All coefficients of all frame functions in all mixed
markings vanish unless the exponents of `u` are nonnegative and the power of
`z^{1/e}` is at least `-n`, with `n = 0` away from the cusp. -/
theorem mixed_pole : ∃ n : ℕ, (S.c ∉ S.C.holes → n = 0) ∧
    ∀ (χ : M.MixedMarking U) (x : M.Entry) (j : U.Var → ℤ), M.mixedCoeff U χ x j ≠ 0 →
      (∀ i, 0 ≤ j (some i)) ∧ -(n : ℤ) ≤ j none := by
  classical
  obtain ⟨L⟩ := M.nonempty_roomLift U
  choose f n hn hf _ using fun p : M.G × M.Entry => L.sweep (M.F.act p.1⁻¹ (M.fn p.2))
  refine ⟨Finset.univ.sup n, fun hc => ?_, fun χ x j hj => ?_⟩
  · exact Finset.sup_eq_bot_iff _ _ |>.mpr fun p _ => hn p hc
  obtain ⟨g, hg⟩ := M.exists_push_eq U ⟨L.marking, L.isMixed⟩ χ
  have hχ : χ.1 (M.fn x) = L.marking (M.F.act g⁻¹ (M.fn x)) := by
    rw [← hg]; rfl
  rw [mixedCoeff, hχ, hf (g, x) j] at hj
  have hnn : 0 ≤ j + Pi.single none (n (g, x) : ℤ) := by
    by_contra hneg
    exact hj (coeff_sew_of_not_nonneg _ hneg)
  have hle : n (g, x) ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ _)
  refine ⟨fun i => by simpa using hnn (some i), ?_⟩
  have := hnn none
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at this
  omega

end MarkedChart

/-- **The bounds (20.1).** The slope constants `N, T` depend only on the
bottom data and the coordinates: not on the level, the centre, the root
order, the marking or the entry. For each marked chart the offset `B` is
nonnegative, light, and common to all mixed markings and all frame
functions. -/
theorem mixed_bounded {S : Bottom} [DecidableEq S.A] (U : Coords S) :
    ∃ (N : ℝ) (T : Finset S.A), 0 ≤ N ∧ ∀ M : MarkedChart S,
      ∃ B : Emb qbar → ℝ, (∀ v, 0 ≤ B v) ∧ Emb.light B ∧
        ∀ (χ : M.MixedMarking U) (x : M.Entry) (v : Emb qbar) (j : U.Var → ℤ),
          v.abv (M.mixedCoeff U χ x j) ≤
            Real.exp (B v + M.mixedRate N T v * U.mixedWeight M.e j) := by
  classical
  obtain ⟨N, T, hN, h⟩ := U.mixed_bound
  refine ⟨N, T, hN, fun M => ?_⟩
  obtain ⟨L⟩ := M.nonempty_roomLift U
  choose B V hB hbound using fun p : M.G × M.Entry => h M (M.F.act p.1⁻¹ (M.fn p.2))
  let term (p : M.G × M.Entry) (v : Emb qbar) : ℝ :=
    B p * (start (V p) M.q v + chord S.C S.c M.q v + M.mixedRate N T v / M.e.val)
  have hterm (p : M.G × M.Entry) (v : Emb qbar) : 0 ≤ term p v :=
    mul_nonneg (hB p) (add_nonneg (add_nonneg start_nn chord_nn)
      (div_nonneg (M.mixedRate_nonneg hN T v) (Nat.cast_nonneg _)))
  have hlight (p : M.G × M.Entry) : Emb.light (term p) := by
    refine Emb.light.const_mul ?_ (B p)
    refine (budget_basic S.C S.c (V p) M.q).light.add ?_
    have := ((M.budget_mixedRate hN T).light.const_mul ((M.e.val : ℝ)⁻¹))
    simpa only [div_eq_inv_mul] using this
  refine ⟨fun v => ∑ p, term p v, fun v => Finset.sum_nonneg fun p _ => hterm p v,
    Emb.light_sum fun p _ => hlight p, fun χ x v j => ?_⟩
  obtain ⟨g, hg⟩ := M.exists_push_eq U ⟨L.marking, L.isMixed⟩ χ
  have hχ : M.mixedCoeff U χ x j = (L.marking (M.F.act g⁻¹ (M.fn x))).coeff j := by
    rw [MarkedChart.mixedCoeff, ← hg]; rfl
  rw [hχ]
  refine (hbound (g, x) L v j).trans (Real.exp_le_exp.mpr ?_)
  have hle : term (g, x) v ≤ ∑ p, term p v :=
    Finset.single_le_sum (fun p _ => hterm p v) (Finset.mem_univ _)
  linarith

end

end SectionConjecture.LogBound.MarkedCharts
