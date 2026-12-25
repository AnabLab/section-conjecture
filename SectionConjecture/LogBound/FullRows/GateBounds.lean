import SectionConjecture.LogBound.ArchDecay.Composite
import SectionConjecture.LogBound.FullRows.ReadingGates
import SectionConjecture.LogBound.WireDecay.Gates
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ValidEvaluation

/-!
# Common bounds of the frozen and the evaluated gates

Lemma 22.1 (`lem:compile5`, trmean.tex l.57–60): the leaf gates have bounded scaled log norms, as
do their inverses, by (20.2) (trmark.tex l.475–478) and the good evaluations. In the Addendum to
Lemma 22.1 this is (W5) (l.1202, 1215): every gate and inverse `U` has `λ log⁺ ‖U‖_v = O(R_*)` at
the evaluations in use, at both places. In Lean it is the common bound `Within` of the gates of
the readings, in raw units, at a receiver (`WireDecay.Within`) and at infinity
(`ArchDecay.Within`).

* `frozenGate_within`: at a receiver, the frozen gate has the common bound `c` when the frozen
  units and their inverses have the local bound `c / W.t k` on eventually all windows, as
  `matched_localBound` gives with `c = R (1/4 + 3 N / 2)` when `W.t k = A λ`.
* `matched_metered`: the archimedean analogue of `matched_localBound`. A unit with the budget `s`
  and its inverse evaluate at a matched point with operator norm at most
  `exp (R (1/4 + 3 N / 2) / (A λ))`. The budget covers every place, and under `Carries` the
  archimedean evaluation has no mesh cost (openai/math `Bulk.op_le_arch`), so the constant is
  the one of the receiver. `tinted_metered`: the same at the port of the complex test, with the
  archimedean cutoff of `PriceRows.ArchTest.test`.
* `evaluated_within`: at infinity, a gate whose matrices are eventually the relabelled
  evaluations of units of series has the common bound `c` when the evaluations of the units and
  their inverses are eventually metered by `c` at the temperatures `W.t k`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open Schanuel Schanuel.Presentation Schanuel.Circuit
open scoped Matrix.Norms.L2Operator

section Frozen

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {J K : Type} [Field K] [Fintype J]
  {ι : Type}

/-- **The common bound of a frozen gate** (Lemma 22.1, trmean.tex l.57–60; the Addendum, (W5) at
the odd prime, l.1215). If on eventually all windows `k` the window is good and the frozen unit
and its inverse have the local bound `c / W.t k` (for example by `matched_localBound`), the
frozen gate has the common bound `c` in raw units. -/
theorem frozenGate_within (W : ValuedEnvironment ι) (R : Reg ι) (P' : ι → Type)
    [∀ k, Fintype (P' k)] [∀ k, DecidableEq (P' k)] (E : ι → LocalPriceExtension p)
    (σ : ι → K →+* ℂ_[p]) (y : ι → J → ℂ_[p]) (rel : ∀ k, R k ≃ P' k)
    (G : ∀ k, (Matrix (P' k) (P' k) (Puiseux J K))ˣ) (good : ι → Prop)
    (h : ∀ k, good k → AbsoluteM (σ k) (y k) (G k).val)
    (h' : ∀ k, good k → AbsoluteM (σ k) (y k) (G k).inv) {c : ℝ}
    (hb : ∀ᶠ k in W.U, ∃ hk : good k,
      MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t k)
        (frozenUnit (E k) (σ k) (y k) (rel k) (G k) (h k hk) (h' k hk)).val ∧
      MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t k)
        (frozenUnit (E k) (σ k) (y k) (rel k) (G k) (h k hk) (h' k hk)).inv) :
    WireDecay.Within (frozenGate W R P' E σ y rel G good h h' ⟨c, hb⟩) c := by
  refine ⟨hb.mono fun k ⟨hk, h₁, _⟩ => ?_, hb.mono fun k ⟨hk, _, h₂⟩ => ?_⟩
  · change MatrixHeight.LocalBound _ _ ((frozenGate W R P' E σ y rel G good h h' _).matrix k).val
    rw [frozenGate_matrix W R P' E σ y rel G good h h' _ hk]
    exact h₁
  · change MatrixHeight.LocalBound _ _ ((frozenGate W R P' E σ y rel G good h h' _).matrix k)⁻¹.val
    rw [frozenGate_matrix W R P' E σ y rel G good h h' _ hk]
    exact h₂

end Frozen

section Arch

variable {J K : Type} [Field K] [NumberField K] [Fintype J] {e : J → ℕ+}

/-- **The gate constant at infinity at a matched point** ((20.2), trmark.tex l.475–478; the
Addendum, (W5) at infinity, l.1215). The archimedean analogue of `matched_localBound`. Let a unit
and its inverse have the budget `s`, and let the point lie on rounded radii (`Rounded S A k r`,
`k ≥ 1`) on which the common cutoff `RowMean.safe s d S A` holds at infinity, with the format
`λ pit S ≤ R N`. Then at the temperature `A λ` the evaluations of the unit and of its inverse
converge absolutely and have operator norm at most `exp (R (1/4 + 3 N / 2) / (A λ))`. -/
theorem matched_metered (σ : K →+* ℂ) (z : J → ℂ) {X' : Type} [Fintype X'] [DecidableEq X']
    (G : (Matrix X' X' (Puiseux J K))ˣ) {s : GrowthBudget K e} (hG : s.Carries G) (d : Level)
    {S r : J → ℝ} {A k N : ℝ} (hA : 0 < A) (hk : 1 ≤ k) (hS : ∀ j, 0 < S j)
    (hr : Rounded S A k r) (hz : ∀ j, ‖z j‖ = rad e r j) (hsafe : RowMean.safe s d S A none σ)
    (hpit : d.lam * s.pit S ≤ d.R * N) :
    (⟨σ, z⟩ : Port J K .arch).Metered (A * d.lam) (d.R * (1 / 4 + 3 * N / 2)) G.val ∧
      (⟨σ, z⟩ : Port J K .arch).Metered (A * d.lam) (d.R * (1 / 4 + 3 * N / 2)) G.inv := by
  obtain ⟨-, hb, hh⟩ := RowMean.valid hS hA.le hsafe
  have hrb := rounded_bounds hA hk hS hr
  have hg : s.h none σ ≤ r := fun j => (h_lt_of_valid hA hS hh (fun j => (hrb j).1) j).le
  have hc := temperature_bound hA rfl d.R_pos hb (fun j => (hrb j).2) hpit d.lam_pos.le
  exact ⟨(hG.1.bulk none σ).metered_arch hG.1.pole (inside_of_eq_rad hz) hg
      (mul_pos hA d.lam_pos) hc,
    (hG.2.bulk none σ).metered_arch hG.2.pole (inside_of_eq_rad hz) hg (mul_pos hA d.lam_pos) hc⟩

/-- **The gate constant at the port of the complex test.** At the tinted port of radii `S`
(`Port.tinted`, as in `VolumeComparison.Test.picture`) and the temperature `λ`, with the
archimedean cutoff `RowMean.safe s d S 1 none` of `PriceRows.ArchTest.test`, the evaluations of
a unit with the budget `s` and of its inverse have operator norm at most
`exp (R (1/4 + 3 N / 2) / λ)` (`matched_metered` with `A = 1`). -/
theorem tinted_metered (σ : K →+* ℂ) (θ : J → Circle) {X' : Type} [Fintype X'] [DecidableEq X']
    (G : (Matrix X' X' (Puiseux J K))ˣ) {s : GrowthBudget K e} (hG : s.Carries G) (d : Level)
    {S : J → ℝ} {N : ℝ} (hS : ∀ j, 0 < S j) (hsafe : RowMean.safe s d S 1 none σ)
    (hpit : d.lam * s.pit S ≤ d.R * N) :
    (Port.tinted σ e S θ).Metered d.lam (d.R * (1 / 4 + 3 * N / 2)) G.val ∧
      (Port.tinted σ e S θ).Metered d.lam (d.R * (1 / 4 + 3 * N / 2)) G.inv := by
  have h := matched_metered σ (tint e S θ) G hG d one_pos le_rfl hS
    (fun j => by simp [(hS j).le]) (norm_tint e S θ) hsafe hpit
  rwa [one_mul] at h

omit [NumberField K] in
/-- **The common bound of an evaluated gate at infinity** (Lemma 22.1, trmean.tex l.57–60; the
Addendum, (W5) at infinity, l.1215). Let the matrices of a complex gate `V` be, on eventually all
windows `k`, the evaluations at an archimedean port `p k` of a unit `G k` of series, relabelled
along `rel k`. If eventually the evaluations of `G k` and of its inverse are metered by `c` at the
temperature `W.t k` (absolute convergence and operator norm at most `exp (c / W.t k)`, for
example by `matched_metered`), then `V` has the common bound `c` in raw units. The inverse
matrices of `V` are then the relabelled evaluations of the inverses, since evaluation is
multiplicative on absolutely convergent series. -/
theorem evaluated_within {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale} (V : X ⇝ X)
    {P' : ι → Type} [∀ k, Fintype (P' k)] [∀ k, DecidableEq (P' k)]
    (p : ι → Port J K .arch) (rel : ∀ k, X k ≃ P' k)
    (G : ∀ k, (Matrix (P' k) (P' k) (Puiseux J K))ˣ) {c : ℝ}
    (hV : ∀ᶠ k in W.U, V.mat k = ((p k).evalM (G k).val).submatrix (rel k) (rel k))
    (hm : ∀ᶠ k in W.U,
      (p k).Metered (W.t k) c (G k).val ∧ (p k).Metered (W.t k) c (G k).inv) :
    ArchDecay.Within V c := by
  refine ArchDecay.Within.of_norm_le ?_ ?_
  · filter_upwards [hV, hm] with k hk hmk
    rw [hk]
    exact (OAI.Analysis.MatrixNorm.l2_opNorm_submatrix_le (rel k).injective (rel k).injective
      _).trans (ValuationType.on_arch.mp hmk.1.cost)
  · filter_upwards [hV, hm] with k hk hmk
    have h1 : V.mat k * ((p k).evalM (G k).inv).submatrix (rel k) (rel k) = 1 := by
      rw [hk, Matrix.submatrix_mul_equiv, ← Port.evalM_mul hmk.1.abs hmk.2.abs, (G k).val_inv,
        Port.evalM_one, Matrix.submatrix_one_equiv]
    have hinv : V.back k = ((p k).evalM (G k).inv).submatrix (rel k) (rel k) := by
      rw [← Matrix.one_mul (((p k).evalM (G k).inv).submatrix (rel k) (rel k)),
        ← MatrixIso.backward V k, Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [hinv]
    exact (OAI.Analysis.MatrixNorm.l2_opNorm_submatrix_le (rel k).injective (rel k).injective
      _).trans (ValuationType.on_arch.mp hmk.2.cost)

end Arch

end

end SectionConjecture.LogBound.FullRows
