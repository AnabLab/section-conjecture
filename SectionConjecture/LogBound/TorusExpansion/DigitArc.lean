import Mathlib.RingTheory.MvPowerSeries.Substitution
import SectionConjecture.LogBound.TorusExpansion.Assemble
import SectionConjecture.LogBound.TorusExpansion.Interpolation

/-!
# The arc in the two blocks of variables

Trperiod 800–838, 946–969. The digit series used in the scalar tape is the
formal substitution in the original chart. In particular a formal identity in
the chart parameters survives at every level of the tape. No analytic
convergence in the receiving complex embedding is needed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates.Radial.Ground

noncomputable section

open OAI.NumberTheory.Transcendence Arith PeriodBounds PolyAction Finset

variable {F J S : Type} [Field F] [Fintype J] {φ : F →+* qbar}
  {v : Emb qbar} {p : Nat.Primes} {b a : ℕ} {w : S → ℕ} {A L : ℝ}

namespace Expansion

private def words (f : MvPowerSeries J F) (x : J → PowerSeries F) (m j : ℕ) : F :=
  ∑ s : Fin j → J, wordCoeff f j s * PowerSeries.coeff m (∏ i, x (s i))

private theorem words_zero (f : MvPowerSeries J F) (x : J → PowerSeries F) (m : ℕ) :
    words f x m 0 = PowerSeries.coeff m (PowerSeries.C (MvPowerSeries.coeff 0 f)) := by
  have he : (index (0 : J →₀ ℕ)).1 = 0 := by simp [index]
  have hz : ∀ s : Fin 0 → J, wordCoeff f 0 s = MvPowerSeries.coeff 0 f := by
    intro s
    have hs : (⟨0, s⟩ : Σ j, Fin j → J) = index 0 :=
      Sigma.ext he.symm (by subsingleton)
    exact (congrArg (fun t : Σ j, Fin j → J => wordCoeff f t.1 t.2) hs).trans
      (wordCoeff_index f 0)
  simpa [words, hz] using
    (PowerSeries.coeff_C_mul m (1 : PowerSeries F) (MvPowerSeries.coeff 0 f)).symm

/-- The formal parameter with its initial factor of time. -/
def timed (t : F) (x : J → PowerSeries F) (i : J) : PowerSeries F :=
  PowerSeries.C t * x i * PowerSeries.X

omit [Fintype J] in
theorem timed_zero (t : F) (x : J → PowerSeries F) (i : J) :
    PowerSeries.constantCoeff (timed t x i) = 0 := by
  simp [timed]

theorem timed_subst (t : F) (x : J → PowerSeries F) :
    MvPowerSeries.HasSubst (timed t x) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (timed_zero t x)

omit [Fintype J] in
private theorem timed_coeff (t : F) (x : J → PowerSeries F) (m j : ℕ) (s : Fin j → J) :
    PowerSeries.coeff m (∏ i, timed t x (s i)) =
      if j ≤ m then t ^ j * PowerSeries.coeff (m - j) (∏ i, x (s i)) else 0 := by
  simp only [timed, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    PowerSeries.coeff_mul_X_pow', ← map_pow, PowerSeries.coeff_C_mul]

/-- Regroup the finite coefficient formula into words of length at most m. -/
private theorem coeff_words (f : MvPowerSeries J F) (t : F) (x : J → PowerSeries F) (m : ℕ) :
    PowerSeries.coeff m (MvPowerSeries.subst (timed t x) f) =
      ∑ j ∈ insert 0 (Icc 1 m), words f (timed t x) m j := by
  let : TopologicalSpace F := ⊥
  let : DiscreteTopology F := ⟨rfl⟩
  let g (d : J →₀ ℕ) := MvPowerSeries.coeff d f *
    PowerSeries.coeff m (monoEval d (timed t x))
  have hg : g.HasFiniteSupport := by
    simpa only [g, monoEval, PowerSeries.coeff, smul_eq_mul] using
      MvPowerSeries.coeff_subst_finite (timed_subst t x) f (Finsupp.single () m)
  have h : HasSum g (PowerSeries.coeff m (MvPowerSeries.subst (timed t x) f)) := by
    apply (summable_of_hasFiniteSupport hg).hasSum_iff.mpr
    rw [tsum_eq_finsum hg, PowerSeries.coeff, MvPowerSeries.coeff_subst (timed_subst t x)]
    simp only [g, monoEval, PowerSeries.coeff, smul_eq_mul]
  let W := fun s : Σ j, Fin j → J => wordCoeff f s.1 s.2 *
    PowerSeries.coeff m (∏ i, timed t x (s.2 i))
  have hw : HasSum W (PowerSeries.coeff m (MvPowerSeries.subst (timed t x) f)) := by
    refine (index_injective.hasSum_iff ?_).mp (h.congr_fun fun d => ?_)
    · rintro ⟨j, s⟩ hs
      simp only [W, wordCoeff_zero f hs, zero_mul]
    · simp only [W, Function.comp_apply, wordCoeff_index, prod_index, g]
  have hs : HasSum (words f (timed t x) m)
      (PowerSeries.coeff m (MvPowerSeries.subst (timed t x) f)) :=
    hw.sigma fun _ => hasSum_fintype _
  refine hs.unique (hasSum_sum_of_ne_finset_zero ?_)
  intro j hj
  have hn : ¬j ≤ m := by simp only [mem_insert, mem_Icc] at hj; omega
  simp [words, timed_coeff, hn]

variable (D : Expansion φ w J a A L) (U : Rule φ v p b) (c : ℕ)
  (y : J → Small φ v U.t b)

/-- Digit series before the common prime power and initial factor of time. -/
def digits (i : J) : PowerSeries F := PowerSeries.mk (fun l => U.d (U.digits (y i) l))

private theorem coeff_degree [CharZero F] (i : S) (m j : ℕ) (hj : j ∈ Icc 1 m) :
    PowerSeries.coeff (m - j) (term (w i) (D.chart.coeff i) U.d (U.digits ∘ y) j) *
        (p.val : F) ^ ((c + 1) * j) / j =
      words (D.series i) (timed ((p.val : F) ^ (c + 1)) (digits U y)) m j := by
  have hp : 0 < j := (mem_Icc.mp hj).1
  have hj₀ : (j : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [term, map_sum, sum_mul, div_eq_iff hj₀, words, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [PowerSeries.coeff_C_mul, D.numerator_chart, timed_coeff, ite_eq_left (mem_Icc.mp hj).2,
    pow_mul]
  simp only [digits, Function.comp_apply]
  ring

/-- The radial formula is the formal substitution for every coordinate,
including the logarithms that were recorded by their numerators. -/
theorem arc_eq_subst [CharZero F] (i : S) :
    U.arc w c D.chart y i =
      MvPowerSeries.subst (timed ((p.val : F) ^ (c + 1)) (digits U y)) (D.series i) := by
  apply PowerSeries.ext
  intro m
  rw [Rule.arc, coordinate, map_add, PowerSeries.coeff_mk, coeff_words,
    sum_insert (by simp), words_zero]
  exact congrArg (_ + ·) (sum_congr rfl fun j hj => D.coeff_degree U c y i m j hj)

end Expansion
end
end SectionConjecture.LogBound.MovingGates.Radial.Ground

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open Division MovingGates.Radial Ground Expansion
open OAI.NumberTheory.Transcendence Arith PeriodBounds

variable {F J S : Type} [Field F] (ψ : F →+* ℂ) (X : S → PowerSeries F)

/-- The starting point of the actual series in the chosen embedding. -/
def arcPoint (i : S) : ℂ := ψ (PowerSeries.constantCoeff (X i))

/-- The trajectory used for all jet orders and all choices of lift at this place. -/
def displacement (i : S) : PowerSeries ℂ :=
  PowerSeries.map ψ (X i) - PowerSeries.C (arcPoint ψ X i)

theorem displacement_zero (i : S) : PowerSeries.constantCoeff (displacement ψ X i) = 0 := by
  rw [displacement, map_sub, PowerSeries.constantCoeff_C, arcPoint,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, sub_self]

section

variable [Fintype J] {φ : F →+* qbar} {v : Emb qbar} {p : Nat.Primes} {b a : ℕ}
  {w : S → ℕ} {A L : ℝ} (D : Expansion φ w J a A L) (U : Rule φ v p b) (c : ℕ)
  (y : J → Small φ v U.t b)

/-- The chart is centered at the value of the full series, including the
torus value at the translate of the origin. -/
def chartDelta (i : S) : MvPowerSeries J ℂ :=
  MvPowerSeries.map ψ (D.series i) - MvPowerSeries.C (ψ (D.chart.center i))

theorem chartDelta_zero (i : S) : MvPowerSeries.constantCoeff (chartDelta ψ D i) = 0 := by
  rw [chartDelta, map_sub, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_map]
  simp [Expansion.chart]

theorem arcPoint_eq (i : S) :
    arcPoint ψ (U.arc w c D.chart y) i = ψ (D.chart.center i) := by
  rw [arcPoint, Rule.arc, coordinate, map_add, PowerSeries.constantCoeff_C,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
  simp

theorem displacement_eq [CharZero F] (i : S) :
    displacement ψ (U.arc w c D.chart y) i =
      MvPowerSeries.subst
        (fun j => MvPowerSeries.map ψ (timed ((p.val : F) ^ (c + 1)) (digits U y) j))
        (chartDelta ψ D i) := by
  have hs := timed_subst ((p.val : F) ^ (c + 1)) (digits U y)
  rw [displacement, arcPoint_eq, D.arc_eq_subst U c y i, PowerSeries.map,
    MvPowerSeries.map_subst hs, chartDelta, MvPowerSeries.subst_sub (hs.map ψ),
    MvPowerSeries.subst_C]
  rfl

end

variable {V τ : Type} [Fintype J] {φ : F →+* qbar} {v : Emb qbar}
  {p : Nat.Primes} {b a h : ℕ} {w : V ⊕ τ → ℕ} {A L : ℝ} (D : Expansion φ w J a A L)
  (U : Rule φ v p b) (c : ℕ) (y : J → Small φ v U.t b)
  (tor : Fin h ↪ τ) (lie : Fin h ↪ V)

/-- One identity in the chart parameters yields the full series identity
on every genuine digit arc. The displacement uses the tape itself. -/
theorem arc_log [CharZero F] (log : Fin h → MvPowerSeries (Fin h) ℂ)
    (hlog : ∀ j, MvPowerSeries.subst (fun k => chartDelta ψ D (.inr (tor k))) (log j) =
      chartDelta ψ D (.inl (lie j))) (j : Fin h) :
    MvPowerSeries.subst
      (fun k => displacement ψ (U.arc w c D.chart y) (.inr (tor k))) (log j) =
      displacement ψ (U.arc w c D.chart y) (.inl (lie j)) := by
  have ht : MvPowerSeries.HasSubst (fun k => chartDelta ψ D (.inr (tor k))) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun k => chartDelta_zero ψ D _
  have hs := (timed_subst ((p.val : F) ^ (c + 1)) (digits U y)).map ψ
  simp_rw [displacement_eq]
  rw [← MvPowerSeries.subst_comp_subst_apply ht hs, hlog]

section Assembled

variable {σ ρ : Type} {n : ℕ} {w₀ : Slots σ ρ n ⊕ τ → ℕ}
  (E : Expansion φ w₀ J a A L)

/-- For the assembled expansion, the unshifted Lie series has zero
constant. The only formal geometric input is the logarithm identity on
the original multivariate chart, before choosing any digit targets. -/
theorem assembled_arc [CharZero F] {g : σ ⊕ τ → MvPowerSeries J F}
    {z : ρ ⊕ Fin n → MvPowerSeries J F} (he : E.series = assemble g z)
    (hz : ∀ j, MvPowerSeries.constantCoeff (z j) = 0)
    (ι : Fin h ↪ ρ ⊕ Fin n) (log : Fin h → MvPowerSeries (Fin h) ℂ)
    (hlog : ∀ j, MvPowerSeries.subst
      (fun k => MvPowerSeries.map ψ (g (.inr (tor k))) -
        MvPowerSeries.C (ψ (MvPowerSeries.constantCoeff (g (.inr (tor k)))))) (log j) =
        MvPowerSeries.map ψ (z (ι j))) :
    let X := U.arc w₀ c E.chart y
    (∀ j, arcPoint ψ X (.inl (.inr (ι j))) = 1) ∧
      ∀ j, MvPowerSeries.subst (fun k => displacement ψ X (.inr (tor k))) (log j) =
        displacement ψ X (.inl (.inr (ι j))) := by
  have hc (i : ρ ⊕ Fin n) : E.chart.center (.inl (.inr i)) = 1 := by
    change MvPowerSeries.coeff 0 (E.series (.inl (.inr i))) = 1
    rw [he, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change MvPowerSeries.constantCoeff (1 + z i) = 1
    rw [map_add, map_one, hz, add_zero]
  refine ⟨fun j => ?_, ?_⟩
  · rw [arcPoint_eq, hc, map_one]
  refine arc_log ψ E U c y tor (ι.trans Function.Embedding.inr) log ?_
  intro j
  change MvPowerSeries.subst (fun k => chartDelta ψ E (.inr (tor k))) (log j) =
    chartDelta ψ E (.inl (.inr (ι j)))
  have ht (k : Fin h) : chartDelta ψ E (.inr (tor k)) =
      MvPowerSeries.map ψ (g (.inr (tor k))) -
        MvPowerSeries.C (ψ (MvPowerSeries.constantCoeff (g (.inr (tor k))))) := by
    simp [chartDelta, Expansion.chart, he, assemble]
  simp_rw [ht]
  rw [hlog, chartDelta, hc, he]
  change MvPowerSeries.map ψ (z (ι j)) =
    MvPowerSeries.map ψ (1 + z (ι j)) - MvPowerSeries.C (ψ 1)
  rw [map_add, map_one, map_one, map_one, add_sub_cancel_left]

end Assembled
end
end SectionConjecture.LogBound.TorusExpansion
