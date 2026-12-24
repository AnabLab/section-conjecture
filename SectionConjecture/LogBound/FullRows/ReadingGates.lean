import SectionConjecture.LogBound.FullRows.Evaluate
import SectionConjecture.LogBound.ValuedAction.Gate
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.Evaluation

/-!
# The gates of the readings at a receiver

Lemma 22.1 (`lem:compile5`) and equation (22.1), at a receiver. At each window `k` of a valued
reading, the leaf gates of the readings are the frozen evaluations, at the embedded tuple of the
window, of the leaf gates of the marked full row, relabelled along the rows of the wire
(`minus_eq_limit_of_absolute`). The gates of a reading need a common local bound `c / W.t k`
(`ValuedAction.Gate.bounds`). The temperatures `W.t k` tend to `0`, so this is the pairing of
temperature and budget of [S]. At the window `k`, let a matrix of series have a budget `s` (pole
order and coefficient bounds at the place above `p`). At a point inside radii `r` strictly above
the depths of `s` there, every entry of its frozen evaluation has absolute value at most
`exp (b + depth r m)` (`Puiseux.Guard.entry_le_ext`, with no loss in the number of entries, and
`LocalPriceExtension.norm`). So it has the local bound `c / W.t k` as soon as
`W.t k * (b + depth r m) ≤ c`.

* `frozen_entry_le`, `localBound_frozen`, `localBound_div`: the entry bounds at the frozen port.
* `frozenUnit`: the relabelled frozen evaluation of a unit matrix of series that converges
  absolutely, with its inverse, as a unit; `frozenUnit_val`, `frozenUnit_inv`,
  `frozenUnit_localBound`.
* `frozenGate`: the gate of a reading whose matrices are the frozen units on a set of windows
  that is eventually everything, and the identity elsewhere; `frozenGate_matrix`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel Schanuel.Presentation Arith Filter
open scoped Classical

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {J K : Type} [Field K] [NumberField K]
  [Fintype J] {e : J → ℕ+}

/-- The prime `p`, as a finite place. -/
abbrev primeAt (p : ℕ) [Fact p.Prime] : Nat.Primes := ⟨p, Fact.out⟩

/-- **The entry bound at the frozen port.** Let a matrix of series have a budget `s`: its pole
order, and coefficient bounds `Guard` at an embedding `σ'` into `ℂ_[p]`. At a point inside the
radii `r`, strictly above the depths of `s` at `σ'`, every entry of its frozen evaluation along an
embedding `σ` with the same absolute values has `ν` at most `exp (b + depth r m)`. -/
theorem frozen_entry_le (box : DenseValueField) (E : LocalPriceExtension p) (σ : K →+* ℂ_[p])
    (y : J → ℂ_[p]) {X' Y' : Type} [Fintype X'] [Fintype Y'] {s : GrowthBudget K e}
    {M : Matrix X' Y' (Puiseux J K)} (hM : s.Holds M) (σ' : K →+* completedAt (some (primeAt p)))
    (compat : ∀ c, ‖σ c‖ = ‖σ' c‖) {r : J → ℝ} (hi : Inside e s.m r y)
    (hg : ∀ j, s.h _ σ' j < r j) (x : X') (x' : Y') :
    ν ((Port.frozen box E σ fun j => glaze E (y j)).evalM M x x') ≤
      Real.exp (s.b _ σ' + depth e r s.m) := by
  rw [Port.evalM_apply]
  change ν ((WithAbs.equiv _) (eval ((glaze E).comp σ) (glaze E ∘ y) (M x x'))) ≤ _
  rw [ReceiverRows.eval_glaze]
  change ν (E.ι (eval σ y (M x x'))) ≤ _
  rw [E.norm]
  exact Guard.entry_le_ext (hM.guard _ σ') hM.pole hi hg compat x x'

/-- The entry bound as a local bound of the relabelled frozen evaluation. -/
theorem localBound_frozen (box : DenseValueField) (E : LocalPriceExtension p) (σ : K →+* ℂ_[p])
    (y : J → ℂ_[p]) {X' P' : Type} [Fintype X'] [Fintype P'] (rel : X' ≃ P')
    {s : GrowthBudget K e} {M : Matrix P' P' (Puiseux J K)} (hM : s.Holds M)
    (σ' : K →+* completedAt (some (primeAt p))) (compat : ∀ c, ‖σ c‖ = ‖σ' c‖) {r : J → ℝ}
    (hi : Inside e s.m r y) (hg : ∀ j, s.h _ σ' j < r j) :
    MatrixHeight.LocalBound (.fin valuationPlace) (s.b _ σ' + depth e r s.m)
      (((Port.frozen box E σ fun j => glaze E (y j)).evalM M).submatrix rel rel) :=
  fun x x' => frozen_entry_le box E σ y hM σ' compat hi hg (rel x) (rel x')

/-- **The local bound at a temperature.** If the temperature `t > 0` times the entry bound is
at most `c`, the relabelled frozen evaluation has the local bound `c / t`. -/
theorem localBound_div (box : DenseValueField) (E : LocalPriceExtension p) (σ : K →+* ℂ_[p])
    (y : J → ℂ_[p]) {X' P' : Type} [Fintype X'] [Fintype P'] (rel : X' ≃ P')
    {s : GrowthBudget K e} {M : Matrix P' P' (Puiseux J K)} (hM : s.Holds M)
    (σ' : K →+* completedAt (some (primeAt p))) (compat : ∀ c, ‖σ c‖ = ‖σ' c‖) {r : J → ℝ}
    (hi : Inside e s.m r y) (hg : ∀ j, s.h _ σ' j < r j) {t c : ℝ} (ht : 0 < t)
    (hc : t * (s.b _ σ' + depth e r s.m) ≤ c) :
    MatrixHeight.LocalBound (.fin valuationPlace) (c / t)
      (((Port.frozen box E σ fun j => glaze E (y j)).evalM M).submatrix rel rel) :=
  fun x x' => (localBound_frozen box E σ y rel hM σ' compat hi hg x x').trans
    (Real.exp_le_exp.mpr ((le_div_iff₀ ht).mpr (by rw [mul_comm]; exact hc)))

section Unit

variable {X' P' : Type} [Fintype X'] [DecidableEq X'] [Fintype P'] [DecidableEq P']

omit [NumberField K] in
/-- The frozen evaluation of a unit matrix of series converging absolutely at `y`, with its
inverse, relabelled along `rel`, as a unit. -/
def frozenUnit (E : LocalPriceExtension p) (σ : K →+* ℂ_[p]) (y : J → ℂ_[p]) (rel : X' ≃ P')
    (G : (Matrix P' P' (Puiseux J K))ˣ) (h : AbsoluteM σ y G.val) (h' : AbsoluteM σ y G.inv) :
    (Matrix X' X' ℂ)ˣ :=
  Units.map (relabel (E.ι.comp (evalRingHom σ y)) rel).toMonoidHom (liftUnit G h h')

omit [NumberField K] in
theorem frozenUnit_val (box : DenseValueField) (E : LocalPriceExtension p) (σ : K →+* ℂ_[p])
    (y : J → ℂ_[p]) (rel : X' ≃ P') (G : (Matrix P' P' (Puiseux J K))ˣ)
    (h : AbsoluteM σ y G.val) (h' : AbsoluteM σ y G.inv) :
    (frozenUnit E σ y rel G h h').val =
      ((Port.frozen box E σ fun j => glaze E (y j)).evalM G.val).submatrix rel rel :=
  (frozen_submatrix box E σ y rel G.val h).symm

omit [NumberField K] in
theorem frozenUnit_inv (box : DenseValueField) (E : LocalPriceExtension p) (σ : K →+* ℂ_[p])
    (y : J → ℂ_[p]) (rel : X' ≃ P') (G : (Matrix P' P' (Puiseux J K))ˣ)
    (h : AbsoluteM σ y G.val) (h' : AbsoluteM σ y G.inv) :
    (frozenUnit E σ y rel G h h').inv =
      ((Port.frozen box E σ fun j => glaze E (y j)).evalM G.inv).submatrix rel rel :=
  (frozen_submatrix box E σ y rel G.inv h').symm

/-- **The local bounds of a frozen unit.** If a unit matrix of series and its inverse have the
budget `s` at the place above `p`, the point lies inside the radii `r` strictly above the depths,
and the temperature `t > 0` times the entry bound is at most `c`, then the frozen unit and its
inverse have the local bound `c / t`. -/
theorem frozenUnit_localBound (E : LocalPriceExtension p) (σ : K →+* ℂ_[p]) (y : J → ℂ_[p])
    (rel : X' ≃ P') (G : (Matrix P' P' (Puiseux J K))ˣ) (h : AbsoluteM σ y G.val)
    (h' : AbsoluteM σ y G.inv) {s : GrowthBudget K e} (hG : s.Holds G.val)
    (hG' : s.Holds G.inv) (σ' : K →+* completedAt (some (primeAt p)))
    (compat : ∀ c, ‖σ c‖ = ‖σ' c‖) {r : J → ℝ} (hi : Inside e s.m r y)
    (hg : ∀ j, s.h _ σ' j < r j) {t c : ℝ} (ht : 0 < t)
    (hc : t * (s.b _ σ' + depth e r s.m) ≤ c) :
    MatrixHeight.LocalBound (.fin valuationPlace) (c / t) (frozenUnit E σ y rel G h h').val ∧
      MatrixHeight.LocalBound (.fin valuationPlace) (c / t) (frozenUnit E σ y rel G h h').inv := by
  rw [frozenUnit_val .full, frozenUnit_inv .full]
  exact ⟨localBound_div .full E σ y rel hG σ' compat hi hg ht hc,
    localBound_div .full E σ y rel hG' σ' compat hi hg ht hc⟩

end Unit

variable {ι : Type}

omit [NumberField K] in
/-- **The gate of a reading from frozen evaluations.** On the windows `k` in `good`, the matrix
is the frozen unit of `G k` at the embedded tuple `y k`, relabelled along the rows `rel k` of the
wire; elsewhere it is the identity. Its common local bound is a constant `c` for which the frozen
units and their inverses have the local bound `c / W.t k` on eventually all windows (for example
by `frozenUnit_localBound`). -/
def frozenGate (W : ValuedEnvironment ι) (R : Reg ι) (P' : ι → Type) [∀ k, Fintype (P' k)]
    [∀ k, DecidableEq (P' k)] (E : ι → LocalPriceExtension p) (σ : ι → K →+* ℂ_[p])
    (y : ι → J → ℂ_[p]) (rel : ∀ k, R k ≃ P' k) (G : ∀ k, (Matrix (P' k) (P' k) (Puiseux J K))ˣ)
    (good : ι → Prop) (h : ∀ k, good k → AbsoluteM (σ k) (y k) (G k).val)
    (h' : ∀ k, good k → AbsoluteM (σ k) (y k) (G k).inv)
    (hb : ∃ c : ℝ, ∀ᶠ k in W.U, ∃ hk : good k,
      MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t k)
        (frozenUnit (E k) (σ k) (y k) (rel k) (G k) (h k hk) (h' k hk)).val ∧
      MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t k)
        (frozenUnit (E k) (σ k) (y k) (rel k) (G k) (h k hk) (h' k hk)).inv) :
    ValuedAction.Gate W R where
  matrix k := if hk : good k then frozenUnit (E k) (σ k) (y k) (rel k) (G k) (h k hk) (h' k hk)
    else 1
  bounds := by
    obtain ⟨c, hc⟩ := hb
    refine ⟨c, hc.mono fun k ⟨hk, h₁, _⟩ => ?_, hc.mono fun k ⟨hk, _, h₂⟩ => ?_⟩
    · rw [dite_eq_left hk]
      exact h₁
    · rw [dite_eq_left hk]
      exact h₂

omit [NumberField K] in
/-- On a good window, the gate is the frozen unit. -/
theorem frozenGate_matrix (W : ValuedEnvironment ι) (R : Reg ι) (P' : ι → Type)
    [∀ k, Fintype (P' k)] [∀ k, DecidableEq (P' k)] (E : ι → LocalPriceExtension p)
    (σ : ι → K →+* ℂ_[p]) (y : ι → J → ℂ_[p]) (rel : ∀ k, R k ≃ P' k)
    (G : ∀ k, (Matrix (P' k) (P' k) (Puiseux J K))ˣ) (good : ι → Prop)
    (h : ∀ k, good k → AbsoluteM (σ k) (y k) (G k).val)
    (h' : ∀ k, good k → AbsoluteM (σ k) (y k) (G k).inv) (hb) {k : ι} (hk : good k) :
    (frozenGate W R P' E σ y rel G good h h' hb).matrix k =
      frozenUnit (E k) (σ k) (y k) (rel k) (G k) (h k hk) (h' k hk) :=
  dite_eq_left hk

end

end SectionConjecture.LogBound.FullRows
