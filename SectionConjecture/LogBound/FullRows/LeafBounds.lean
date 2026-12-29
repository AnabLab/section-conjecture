import SectionConjecture.LogBound.FullRows.MatchedLeaves
import SectionConjecture.LogBound.FullRows.ReadingGates

/-!
# The bounds of the leaf gates at a receiver

Part of #2101 (package F of #2098). The leaf gates `Leaves.gates` of a calculation at a receiver
need a common local bound for the frozen units of every letter (`Leaves.Bounded`): a constant `c`
with the local bound `c / W.t k` on eventually all windows. The frozen units get it from
`matched_localBound` (Lemma 22.1, `lem:compile5`, at a matched point): if the gate and its inverse
have a budget, the point lies on rounded radii with the common cutoff `RowMean.safe`, and the
format `λ pit S ≤ R N` holds, then the bound is `R (1/4 + 3 N / 2) / (A λ)` at the temperature
`A λ`. The constant depends only on the level and the size.

* `MatchedBudget`: the hypotheses of `matched_localBound` at one window, at the temperature `t`.
* `MatchedBudget.localBound`: the local bound of the frozen unit and of its inverse.
* `Leaves.bounded_of_budget`: the leaves are bounded if every letter has a matched budget on
  eventually all windows, with one level and one size.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel Schanuel.Presentation Arith Filter
open scoped Classical

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime]

/-- **A matched budget** of a unit `G` at the tuple `y`, at the temperature `t`, for the level `d`
and the size `N`: the hypotheses of `matched_localBound`. The unit and its inverse have a budget
`s`, the embedding `σ` has the absolute values of an embedding `σ'` into the completion at `p`,
the tuple lies on rounded radii `W` around `S / A` (`Rounded S A κ W`, `κ ≥ 1`) on which the common
cutoff `RowMean.safe s d S A` holds, the format `λ pit S ≤ R N` holds, and `t = A λ`. -/
def MatchedBudget {J K P' : Type} [Field K] [NumberField K] [Fintype J] [Fintype P']
    [DecidableEq P'] (σ : K →+* ℂ_[p]) (y : J → ℂ_[p]) (G : (Matrix P' P' (Puiseux J K))ˣ)
    (d : Level) (N t : ℝ) : Prop :=
  ∃ (e : J → ℕ+) (s : GrowthBudget K e) (σ' : K →+* completedAt (some (primeAt p)))
    (S W : J → ℝ) (A κ : ℝ), s.Carries G ∧ (∀ c, ‖σ c‖ = ‖σ' c‖) ∧ 0 < A ∧ 1 ≤ κ ∧
    (∀ j, 0 < S j) ∧ Rounded S A κ W ∧ (∀ j, ‖y j‖ = rad e W j) ∧
    RowMean.safe s d S A (some (primeAt p)) σ' ∧ d.lam * s.pit S ≤ d.R * N ∧ t = A * d.lam

/-- **The local bound from a matched budget**: the frozen unit and its inverse have the local
bound `R (1/4 + 3 N / 2) / t`. -/
theorem MatchedBudget.localBound (E : LocalPriceExtension p) {J K X' P' : Type} [Field K]
    [NumberField K] [Fintype J] [Fintype X'] [DecidableEq X'] [Fintype P'] [DecidableEq P']
    {σ : K →+* ℂ_[p]} {y : J → ℂ_[p]} (rel : X' ≃ P') {G : (Matrix P' P' (Puiseux J K))ˣ}
    {d : Level} {N t : ℝ} (hb : MatchedBudget σ y G d N t) (h : AbsoluteM σ y G.val)
    (h' : AbsoluteM σ y G.inv) :
    MatrixHeight.LocalBound (.fin valuationPlace) (d.R * (1 / 4 + 3 * N / 2) / t)
        (frozenUnit E σ y rel G h h').val ∧
      MatrixHeight.LocalBound (.fin valuationPlace) (d.R * (1 / 4 + 3 * N / 2) / t)
        (frozenUnit E σ y rel G h h').inv := by
  obtain ⟨e, s, σ', S, W, A, κ, hG, hc, hA, hκ, hS, hW, hy, hsafe, hpit, rfl⟩ := hb
  exact matched_localBound E σ y rel G h h' hG σ' hc d hA hκ hS hW hy hsafe hpit

namespace Leaves

variable {ι : Type} {W : ValuedEnvironment ι} {R : Reg ι} {α : Type}
  (A : Leaves (p := p) R α) (E : ι → LocalPriceExtension p)

/-- **Bounded leaves from matched budgets.** If for every letter there are a level and a size such
that, on eventually all windows, the window is good and the gate of the letter has a matched
budget at the temperature of the window, then the frozen units of the leaves have a common local
bound. -/
theorem bounded_of_budget [∀ k, NumberField (A.K k)]
    (h : ∀ a, ∃ (d : Level) (N : ℝ), ∀ᶠ k in W.U, A.good k ∧
      MatchedBudget (A.σ k) (A.y k) (A.G k a) d N (W.t k)) :
    A.Bounded (W := W) E := by
  intro a
  obtain ⟨d, N, hk⟩ := h a
  exact ⟨d.R * (1 / 4 + 3 * N / 2), hk.mono fun k ⟨hg, hb⟩ =>
    ⟨hg, hb.localBound (E k) (A.rel k) (A.conv k hg a) (A.conv' k hg a)⟩⟩

end Leaves

end

end SectionConjecture.LogBound.FullRows
