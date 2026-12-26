import SectionConjecture.LogBound.KummerPanel.Four
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration.PeriodSystem

/-!
# The Kummer generator as a good coefficient system

The period matrix still satisfies the connection equation for `dlog y`.
Its first column spans the Hodge line, while the second Betti coordinate
spans the weight-zero line. These are the standard shapes needed by `wrap`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FlagInterpolation
open OAI.AlgebraicGeometry.ZilberPink Jacobi.PeriodGeneration
open Matrix

variable {H : Hall}

/-- A standard filtration in the de Rham frame gives algebraic projectors. -/
lemma projectors_of_std {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 H n}
    (d : n → ℤ) (h : ∀ s, (V.fiber s).F = push (V.P s).val (std d)) (p : ℤ) :
    ∃ f, V.Projector p f := by
  refine ⟨diagonal (fun i => if d i < p then 0 else 1), ?_, fun s => ?_⟩
  · unfold IsIdempotentElem
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  rw [h, push, diagonal_map (map_zero (H.eval s)), mulVecLin_mul, LinearMap.range_comp]
  congr 1
  ext v
  rw [mem_std, LinearMap.mem_range]
  constructor
  · intro hv
    refine ⟨v, funext fun i => ?_⟩
    rw [Matrix.mulVecLin_apply, mulVec_diagonal]
    by_cases hi : d i < p
    · simp [hi, hv i hi]
    · simp [hi]
  · rintro ⟨u, rfl⟩ i hi
    simp [mulVec_diagonal, hi]

variable {y : H.Aˣ} {z : C(H.Mark, ℂ)} (hz : ∀ s, Complex.exp (z s) = H.eval s y)
include hz

/-- Loop of weight two and path of weight zero. -/
theorem fourPanel_W (s : H.Mark) (p : ℤ) :
    ((fourPanel hz).fiber s).W p = std (-![2, 0]) (-p) := by
  change kW p = _
  unfold kW
  split_ifs with h k
  · symm
    apply std_bot.mpr
    intro i
    fin_cases i <;> simp <;> omega
  · ext v
    rw [mem_lineW, mem_std, Fin.forall_fin_two]
    simp [show p < 2 by omega, show 0 ≤ p by omega]
  · symm
    apply std_top.mpr
    intro i
    fin_cases i <;> simp <;> omega

/-- The Hodge line is the first period column, of degree one. -/
theorem fourPanel_F (s : H.Mark) :
    ((fourPanel hz).fiber s).F = push ((fourPanel hz).P s).val (std ![1, 0]) := by
  funext p
  change kF (4 * z s) p = (std ![1, 0] p).map _
  by_cases hp : p ≤ 0
  · rw [kF_of_nonpos hp, std_top.mpr (by intro i; fin_cases i <;> simp <;> omega),
      Submodule.map_top, eq_comm, LinearMap.range_eq_top]
    exact mulVec_surjective_iff_isUnit.mpr ((fourPanel hz).P s).isUnit
  by_cases hp' : p = 1
  · subst p
    rw [kF_one, fourPanel_P]
    ext v
    rw [Submodule.mem_span_singleton, Submodule.mem_map]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨![4 * a, 0], mem_std.mpr ?_, ?_⟩
      · intro i
        fin_cases i <;> simp
      · ext i
        fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    · rintro ⟨u, hu, rfl⟩
      have h1 : u 1 = 0 := mem_std.mp hu 1 (by decide)
      refine ⟨u 0 / 4, ?_⟩
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, h1] <;> ring
  rw [kF_of_two_le (by omega), std_bot.mpr (by intro i; fin_cases i <;> simp <;> omega),
    Submodule.map_bot]

/-- The rational Betti change preserves the logarithmic connection. -/
theorem fourPanel_fits : (fourPanel hz).Fits (form y) := by
  intro g i j
  simp only [fourPanel_P]
  fin_cases i <;> fin_cases j
  · simpa [form, Matrix.mul_apply, Fin.sum_univ_two] using
      hasDerivAt_const (0 : ℂ) (tatePeriod / 4)
  · simpa [form, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  · convert hasDerivAt_log hz g using 1 <;> simp [form, Matrix.mul_apply, Fin.sum_univ_two]
  · simpa [form, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const (0 : ℂ) (1 : ℂ)

/-- The rescaled panel is sound. Transversality can be checked on the same
filtration for the logarithm `4z` of the fourth power. -/
theorem fourPanel_sound : (fourPanel hz).Sound where
  cont := continuous_lowerUnit continuous_const z.continuous
  fits := ⟨form y, fourPanel_fits hz⟩
  alg := projectors_of_std ![1, 0] (fourPanel_F hz)
  griff := by
    let w : C(H.Mark, ℂ) := ⟨fun s => 4 * z s, continuous_const.mul z.continuous⟩
    have hw (s) : Complex.exp (w s) = H.eval s (↑(y ^ 4) : H.A) := by
      change Complex.exp (4 * z s) = _
      simpa [hz] using Complex.exp_nat_mul (z s) 4
    exact (sound (y := y ^ 4) (z := w) hw).griff

/-- The rescaled Kummer generator admits a good presentation over the given base. -/
theorem fourPanel_good (hi : Complex.I ∈ H.E) :
    ∃ i, ∃ b : Box (n := FI.of (Fin 2)) i (fourPanel hz), b.X.Good :=
  wrap (n := FI.of (Fin 2)) (fourPanel hz) (fourPanel_sound hz) (fourPanel_moderate hz)
    (fourSystem_level hz hi) ![2, 0] ![1, 0] (fourPanel_W hz) (fourPanel_F hz)

end SectionConjecture.LogBound.KummerPanel
