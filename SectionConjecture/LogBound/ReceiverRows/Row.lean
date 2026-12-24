import SectionConjecture.LogBound.Hubs.Analytic
import SectionConjecture.LogBound.Hubs.Simultaneous
import SectionConjecture.LogBound.Matched.Measurable

/-!
# The receiver row on the common torus

Section 23.7, the matched internal row of (23.3) at the common
receiver, before the hub limit. The proof of [S] Proposition
`prop:comparison-volume` (lines 6640–6797) expands the stitched
test matrix as a Laurent series in the torus variables. The
thermal volume at the generic phase is then the supremum over the
unit torus, at every hub position.

Here the same test is a `Hubs.Row` on a common torus `Fin N`,
where each variable `j` reads the coordinate `slot j`, raised to
its winding number. The coefficients are those of the series.
Divergent entries vanish identically on the torus, as in the
totalized evaluation. The pivot columns give the right inverse,
with entries the inverse column scalars. This is
the scored pivot property of [S], §8.

The final theorem identifies the receiver volume at the generic
phase with the limit of the best values of this row:
`vol_eq`.
-/

open Filter Topology

namespace SectionConjecture.LogBound.ReceiverRows

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.Presentation Schanuel.ThermalPrice PeriodBounds Tensor
open VolumeComparison VolumeComparison.GaussNorm VolumeComparison.PriceSelection
open VolumeComparison.Puiseux PadicSchanuel.LocalWeights
open Hubs Hubs.Laurent UnitGrid

variable {p N : ℕ} [Fact p.Prime] {M : PortLayout} {Y : Finset ℝ} {Q C J K : Type}
  [Field K] [Fintype Q] [Fintype C] [Nonempty C] [Fintype J]

section Coordinates

variable (slot : J → Fin N)

/-- The coordinates of the common torus read by the variables. -/
def restrict (z : Torus p N) (j : J) : ℂ_[p] := (z (slot j)).val

/-- Exponents on the common torus. Variables sharing a coordinate
add their exponents. -/
def expo (wind : J → ℕ) (n : J → ℤ) (l : Fin N) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j => slot j = l), (wind j : ℤ) * n j

private theorem zpow_finset_sum {ι : Type} {a : ℂ_[p]} (ha : a ≠ 0) (s : Finset ι)
    (m : ι → ℤ) : a ^ (∑ i ∈ s, m i) = ∏ i ∈ s, a ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ ha, ih]

theorem character_expo (wind : J → ℕ) (n : J → ℤ) (z : Torus p N) :
    character (expo slot wind n) z = mon (restrict slot z) (Matched.indices wind n) := by
  unfold character expo mon Matched.indices restrict
  rw [← Finset.prod_fiberwise Finset.univ slot
    (fun j => (z (slot j)).val ^ ((wind j : ℤ) * n j))]
  refine Finset.prod_congr rfl fun l _ => ?_
  have hz : (z l).val ≠ 0 := norm_ne_zero_iff.mp (by rw [(z l).property]; exact one_ne_zero)
  rw [zpow_finset_sum hz]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [(Finset.mem_filter.mp hj).2]

omit [Fintype J] in
theorem restrict_mem (z : Torus p N) : restrict slot z ∈ {z : J → ℂ_[p] | ∀ j, ‖z j‖ = 1} :=
  fun j => (z (slot j)).property

omit [Fintype J] in
/-- An injective assignment of coordinates reaches every tuple of
units in the variables. -/
theorem restrict_onto (hs : Function.Injective slot) {x : J → ℂ_[p]} (hx : ∀ j, ‖x j‖ = 1) :
    ∃ z : Torus p N, restrict slot z = x := by
  let y : J → {a : ℂ_[p] // ‖a‖ = 1} := fun j => ⟨x j, hx j⟩
  refine ⟨Function.extend slot y fun _ => ⟨1, norm_one⟩, funext fun j => ?_⟩
  simp only [restrict, hs.extend_apply, y]

end Coordinates

section Summable

variable {ι : Type}

/-- Multiplying by units of the torus does not change summability. -/
theorem summable_mul_iff (f g : ι → ℂ_[p]) (hg : ∀ i, ‖g i‖ = 1) :
    Summable (fun i => f i * g i) ↔ Summable f := by
  have he : Tendsto (fun i => f i * g i) cofinite (𝓝 0) ↔ Tendsto f cofinite (𝓝 0) := by
    have hn : (fun i => ‖f i * g i‖) = fun i => ‖f i‖ := by
      funext i
      rw [norm_mul, hg, mul_one]
    rw [tendsto_zero_iff_norm_tendsto_zero, hn, ← tendsto_zero_iff_norm_tendsto_zero]
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, he]

end Summable

variable (T : VolumeComparison.Test M Y Q C J K) (y : Y) (σ : K →+* ℂ_[p]) (w : C → ℂ_[p])
  (x : J → ℂ_[p]) (wind : J → ℕ) (slot : J → Fin N)

/-- The stitched test matrix at a point of the common torus,
with column scalars. -/
def matrix (z : Torus p N) : Matrix (Q × M.port) (bands M Y C).port ℂ_[p] :=
  Matrix.of fun i k => panel T y σ w (fun j => x j * restrict slot z j ^ wind j) (i, k)

/-- Laurent coefficients of an entry, with the scalars and radii. -/
def raw (n : J → ℤ) : Matrix (Q × M.port) (bands M Y C).port ℂ_[p] :=
  Matrix.of fun i k => w (k.1 y) * term σ x (vec (stitch M Y T.block) (i, k)) n

open scoped Classical in
/-- Coefficients of the row. A divergent entry is zero on the
whole torus, so its coefficients are taken to be zero. -/
def coeff (n : J → ℤ) : Matrix (Q × M.port) (bands M Y C).port ℂ_[p] :=
  Matrix.of fun i k => if Summable fun n => raw T y σ w x n i k then raw T y σ w x n i k else 0

omit [Fintype Q] in
theorem coeff_tendsto (i : Q × M.port) (k : (bands M Y C).port) :
    Tendsto (fun n => coeff T y σ w x n i k) cofinite (𝓝 0) := by
  by_cases hs : Summable fun n => raw T y σ w x n i k
  · simp only [coeff, Matrix.of_apply, hs, ↓reduceIte]
    exact hs.tendsto_cofinite_zero
  · simp only [coeff, Matrix.of_apply, hs, ↓reduceIte]
    exact tendsto_const_nhds

/-- All but finitely many coefficient matrices are small. -/
theorem coeff_tail (δ : ℝ) (hδ : 0 < δ) : ∃ s : Finset (J → ℤ), ∀ n, n ∉ s →
    EntrywiseNormBound (coeff T y σ w x n) δ := by
  have hf (a : (Q × M.port) × (bands M Y C).port) :
      {n | ¬ ‖coeff T y σ w x n a.1 a.2‖ < δ}.Finite := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.mp
      (coeff_tendsto T y σ w x a.1 a.2)).eventually (gt_mem_nhds hδ)
    exact Filter.eventually_cofinite.mp h
  refine ⟨(Set.finite_iUnion hf).toFinset, fun n hn => ⟨hδ.le, fun i k => ?_⟩⟩
  by_contra hc
  apply hn
  rw [Set.Finite.mem_toFinset, Set.mem_iUnion]
  exact ⟨(i, k), fun h => hc h.le⟩

/-- A uniform bound for all coefficient matrices. -/
theorem coeff_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ n, EntrywiseNormBound (coeff T y σ w x n) A := by
  obtain ⟨s, hs⟩ := coeff_tail T y σ w x 1 one_pos
  let A := 1 + ∑ n ∈ s, ∑ i, ∑ k, ‖coeff T y σ w x n i k‖
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨A, zero_le_one.trans hA, fun n => ⟨zero_le_one.trans hA, fun i k => ?_⟩⟩
  by_cases hn : n ∈ s
  · have h₁ : ‖coeff T y σ w x n i k‖ ≤ ∑ k, ‖coeff T y σ w x n i k‖ :=
      Finset.single_le_sum (f := fun k => ‖coeff T y σ w x n i k‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    have h₂ : ∑ k, ‖coeff T y σ w x n i k‖ ≤ ∑ i, ∑ k, ‖coeff T y σ w x n i k‖ :=
      Finset.single_le_sum (f := fun i => ∑ k, ‖coeff T y σ w x n i k‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    have h₃ : ∑ i, ∑ k, ‖coeff T y σ w x n i k‖ ≤
        ∑ n ∈ s, ∑ i, ∑ k, ‖coeff T y σ w x n i k‖ :=
      Finset.single_le_sum (f := fun n => ∑ i, ∑ k, ‖coeff T y σ w x n i k‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hn
    exact h₁.trans (h₂.trans (h₃.trans (le_add_of_nonneg_left zero_le_one)))
  · exact ((hs n hn).2 i k).trans hA

omit [Fintype Q] in
/-- The entries of the row are their Laurent expansions. -/
theorem hasSum (z : Torus p N) (i : Q × M.port) (k : (bands M Y C).port) :
    HasSum (fun n => coeff T y σ w x n i k * character (expo slot wind n) z)
      (matrix T y σ w x wind slot z i k) := by
  have hm : matrix T y σ w x wind slot z i k =
      ∑' n, raw T y σ w x n i k * character (expo slot wind n) z := by
    simp only [matrix, raw, Matrix.of_apply, panel, character_expo]
    exact Matched.torus wind σ _ x (restrict slot z) _
  have hu := summable_mul_iff (fun n => raw T y σ w x n i k)
    (fun n => character (expo slot wind n) z) (fun n => norm_character _ z)
  by_cases hs : Summable fun n => raw T y σ w x n i k
  · simp only [coeff, Matrix.of_apply, hs, ↓reduceIte]
    rw [hm]
    exact (hu.mpr hs).hasSum
  · simp only [coeff, Matrix.of_apply, hs, ↓reduceIte, zero_mul]
    rw [hm, tsum_eq_zero_of_not_summable (fun h => hs (hu.mp h))]
    exact hasSum_zero

/-- The row has a uniformly convergent expansion on the torus. -/
theorem expansion : ∃ A, Expansion (expo slot wind) (coeff T y σ w x)
    (matrix T y σ w x wind slot) A := by
  obtain ⟨A, hA, hb⟩ := coeff_bound T y σ w x
  exact ⟨A, hA, hb, coeff_tail T y σ w x, hasSum T y σ w x wind slot⟩

/-- The pivot column of a row index. -/
def pivotCol (i : Q × M.port) : (bands M Y C).port := ((fun _ => T.pivot i.1), i.2)

open scoped Classical in
/-- The right inverse supported on the pivot columns. -/
def inverse : Matrix (bands M Y C).port (Q × M.port) ℂ_[p] :=
  Matrix.of fun k i => if k = pivotCol T i then (w (T.pivot i.1))⁻¹ else 0

omit [Fintype Q] in
open scoped Classical in
theorem matrix_pivot (z : Torus p N) (i i' : Q × M.port) :
    matrix T y σ w x wind slot z i (pivotCol T i') =
      if i = i' then w (T.pivot i'.1) else 0 := by
  classical
  simp only [matrix, Matrix.of_apply, panel, pivotCol, vec]
  rw [stitch_sync _ _ _ T.nonempty, T.pivoted']
  obtain ⟨q, a⟩ := i
  obtain ⟨q', a'⟩ := i'
  by_cases hq : q = q'
  · by_cases ha : a = a'
    · subst hq
      subst ha
      rw [ite_eq_left rfl, Matrix.one_apply_eq, eval_one, mul_one, ite_eq_left rfl]
    · simp [hq, ha]
  · simp [hq]

omit [Fintype Q] in
open scoped Classical in
theorem mul_inverse (hw : ∀ c, w c ≠ 0) (z : Torus p N) :
    matrix T y σ w x wind slot z * inverse T w = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Finset.sum_eq_single (pivotCol T i')]
  · rw [matrix_pivot, Matrix.one_apply]
    simp only [inverse, Matrix.of_apply, ↓reduceIte]
    split_ifs with h
    · subst h
      exact mul_inv_cancel₀ (hw _)
    · exact zero_mul _
  · intro k _ hk
    simp [inverse, hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Bound for the inverse column scalars. -/
def scalarBound : ℝ := 1 + ∑ c, ‖(w c)⁻¹‖

omit [Nonempty C] in
theorem scalarBound_pos : 0 < scalarBound w :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _)

omit [Fintype Q] [Fintype J] in
theorem inverse_bound : EntrywiseNormBound (inverse T w) (scalarBound w) := by
  refine ⟨(scalarBound_pos w).le, fun k i => ?_⟩
  simp only [inverse, Matrix.of_apply]
  split_ifs
  · exact (Finset.single_le_sum (f := fun c => ‖(w c)⁻¹‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ _)).trans (le_add_of_nonneg_left zero_le_one)
  · exact (show ‖(0 : ℂ_[p])‖ ≤ scalarBound w by
      rw [norm_zero]; exact (scalarBound_pos w).le)

variable [Nonempty Q] {θ : ℝ}

open scoped Classical in
/-- The receiver row on the common torus, on the east side with
the bank of the bands as its cloud. -/
def row (hw : ∀ c, w c ≠ 0) (P : NonarchimedeanPrice ℂ_[p] θ) : Row p N :=
  Row.ofExpansion P .east (bands M Y C).bank (expansion T y σ w x wind slot).choose_spec
    (scalarBound_pos w) fun z => ⟨inverse T w, mul_inverse T y σ w x wind slot hw z,
      inverse_bound T w⟩

variable (hw : ∀ c, w c ≠ 0) (P : NonarchimedeanPrice ℂ_[p] θ)

@[simp] theorem row_T (z : Torus p N) : (row T y σ w x wind slot hw P).T z =
    matrix T y σ w x wind slot z := rfl

/-- The value of the row is the log price of the panel at the
corresponding tuple of units in the variables. -/
theorem row_value (z : Torus p N) (h : ℝ) :
    (row T y σ w x wind slot hw P).value z h =
      Real.log (P.ρ ((Layout.atom (Side.east.hub h) (Q × M.port)).prod (bands M Y C).bank)
        (panel T y σ w (fun j => x j * restrict slot z j ^ wind j))) -
      h * Real.log (Fintype.card (Q × M.port)) := rfl

/-- An abstract form of the comparison: if a supremum over a set
is attained along a sequence, the same holds for the logarithm,
when computed over any parametrization of the set. -/
theorem iSup_log_of_hit {I S Z : Type} {u : Ultrafilter I} {s : Set S} {seq : I → S}
    {f : S → ℝ} {r : ℝ} (hh : Hit u s seq f r) (π : Z → S) (hπ : ∀ z, π z ∈ s)
    (honto : ∀ a ∈ s, ∃ z, π z = a) (hpos : ∀ z, 0 < f (π z)) (c : ℝ) :
    ⨆ z, (Real.log (f (π z)) - c) = Real.log r - c := by
  have hn : Nonempty I := Filter.nonempty_of_neBot u.toFilter
  obtain ⟨i₀⟩ := hn
  obtain ⟨z₀, hz₀⟩ := honto _ (hh.mem i₀)
  have hr : 0 < r := (hpos z₀).trans_le (hz₀ ▸ hh.upper _ (hh.mem i₀))
  have hle (z : Z) : Real.log (f (π z)) - c ≤ Real.log r - c :=
    sub_le_sub_right (Real.log_le_log (hpos z) (hh.upper _ (hπ z))) c
  have hb : BddAbove (Set.range fun z => Real.log (f (π z)) - c) :=
    ⟨Real.log r - c, Set.forall_mem_range.mpr hle⟩
  have : Nonempty Z := ⟨z₀⟩
  refine le_antisymm (ciSup_le hle) ?_
  have ht : Tendsto (fun i => Real.log (f (seq i)) - c) u (𝓝 (Real.log r - c)) :=
    ((Real.continuousAt_log hr.ne').tendsto.comp hh.lim).sub_const c
  refine le_of_tendsto ht (Eventually.of_forall fun i => ?_)
  obtain ⟨z, hz⟩ := honto _ (hh.mem i)
  have := le_ciSup hb z
  simp only [hz] at this
  exact this

variable [HasFullValueGroup]

/-- **Generic phase as best value.** At the generic phase of a
fountain the receiver volume of the test equals the limit, as the
hub recedes, of the best values of the row over the common torus.
The phase indices and the coordinates on the torus need only be
injective. -/
theorem vol_eq (pool : Fountain p) (phase : J → ℕ) (hp : Function.Injective phase)
    (wind : J → ℕ+) (hs : Function.Injective slot) :
    T.vol (.frozen .full pool.deluge.lift σ (pool.swirl phase wind x)) (pool.deluge.ι ∘ w)
        (pool.deluge.lift.up P) =
      (row T y σ w x (fun j => (wind j : ℕ)) slot hw P).bestLimit := by
  unfold Test.vol Row.bestLimit
  congr 1
  funext h
  have hh := (Matched.attained T (Matched.ringlet pool phase hp) (fun j => (wind j : ℕ)) y σ w x).2
    ((Layout.atom (Side.east.hub h) (Q × M.port)).prod (bands M Y C).bank) P
  have hv := iSup_log_of_hit hh (restrict slot) (restrict_mem slot)
    (fun a ha => restrict_onto slot hs ha)
    (fun z => by
      classical
      have hne : vec (matrix T y σ w x (fun j => (wind j : ℕ)) slot z) ≠ 0 :=
        vec_ne_zero_of_inverse (mul_inverse T y σ w x _ slot hw z)
      have he := P.exp_log ((Layout.atom (Side.east.hub h) (Q × M.port)).prod (bands M Y C).bank)
        hne
      change 0 < P.ρ _ (vec (matrix T y σ w x (fun j => (wind j : ℕ)) slot z))
      rw [← he]
      exact Real.exp_pos _)
    (h * Real.log (Fintype.card (Q × M.port)))
  unfold Row.best
  simp only [row_value]
  rw [hv]
  simp only [Test.fee, water, splash, add_zero, ValuationType.cost, PortLayout.scene,
    dite_eq_left (inferInstance : Nonempty (Q × M.port))]
  rfl

end
end SectionConjecture.LogBound.ReceiverRows
