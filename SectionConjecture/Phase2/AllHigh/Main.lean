import SectionConjecture.Phase2.AllHigh.Balancing
import SectionConjecture.Phase2.AllHigh.Positivity

/-!
# Lower bound for rational homomorphisms near the limit

Assembly of the argument for `thm:all-high` in §4 of *The Abelian Zilber–Pink Conjecture* (24
September 2026, `04-high.tex`, lines 193–436). Tangent positivity holds on a rational box around
the limiting coefficients. With at least two factors the height inequality on this box and the
dyadic balancing give the bound. A single factor is duplicated along a violating subsequence
(lines 435–436).
-/

open SAV CategoryTheory AlgebraicGeometry Module
open Filter (Tendsto atTop)
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

open AV

variable {k : Type} [Field k] {G : AbVar k}

section Duplication

/-- The diagonal family on two copies of a single factor. -/
noncomputable def dupFamily {m : ℕ} (F : Fin m → Fin 1 → Fin 1 → (G.Point k →+ G.Point k))
    (a : Fin m) (l j : Fin 2) : G.Point k →+ G.Point k :=
  if l = j then F a 0 0 else 0

/-- The diagonal entries of the diagonal family. -/
theorem dupFamily_self {m : ℕ} (F : Fin m → Fin 1 → Fin 1 → (G.Point k →+ G.Point k))
    (a : Fin m) (l : Fin 2) : dupFamily F a l l = F a 0 0 := ite_eq_left rfl

/-- The other entries of the diagonal family. -/
theorem dupFamily_ne {m : ℕ} (F : Fin m → Fin 1 → Fin 1 → (G.Point k →+ G.Point k))
    (a : Fin m) {l j : Fin 2} (h : j ≠ l) : dupFamily F a l j = 0 := ite_eq_right h.symm

/-- The diagonal family consists of represented homomorphisms. -/
theorem dupFamily_represented {m : ℕ} {F : Fin m → Fin 1 → Fin 1 → (G.Point k →+ G.Point k)}
    (hF : ∀ a l j, Represented (F a l j)) (a : Fin m) (l j : Fin 2) :
    Represented (dupFamily F a l j) := by
  unfold dupFamily
  split
  · exact hF a 0 0
  · exact Represented.zero

/-- The normalized image under the diagonal family. -/
theorem dupFamily_sum {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (h : G.Point k →+ V) (F : Fin m → Fin 1 → Fin 1 → (G.Point k →+ G.Point k)) (q : Fin m → ℝ)
    (r : Fin 2 → ℝ) (y : Fin 2 → G.Point k) (l : Fin 2) :
    ∑ a, ∑ j, q a • (r j • h (dupFamily F a l j (y j))) =
      ∑ a, q a • (r l • h (F a 0 0 (y l))) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single l]
  · rw [dupFamily_self]
  · intro j _ hj
    rw [dupFamily_ne F a hj, AddMonoidHom.zero_apply, map_zero, smul_zero, smul_zero]
  · exact fun hl => absurd (Finset.mem_univ l) hl

variable [Algebra k ℂ]

/-- The differential depends only on the homomorphism. -/
theorem lieMap_congr {f g : G.Point k →+ G.Point k} (e : f = g) (hf : Represented f)
    (hg : Represented g) : lieMap hf = lieMap hg := by
  subst e
  rfl

variable [IsAlgClosed k]

/-- The diagonal family acts on the Lie algebra of each copy as the original one. -/
theorem lieMatrix_dupFamily {m : ℕ} {F : Fin m → Fin 1 → Fin 1 → (G.Point k →+ G.Point k)}
    (hF : ∀ a l j, Represented (F a l j)) (q : Fin m → ℝ) (v : Fin 2 → LieC G) (l : Fin 2)
    (v' : Fin 1 → LieC G) (hv : v' 0 = v l) :
    lieMatrix (dupFamily F) (dupFamily_represented hF) q v l = lieMatrix F hF q v' 0 := by
  rw [lieMatrix_apply, lieMatrix_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_one, hv, Finset.sum_eq_single l]
  · rw [lieMap_congr (dupFamily_self F a l) (dupFamily_represented hF a l l) (hF a 0 0)]
  · intro j _ hj
    rw [lieMap_congr (dupFamily_ne F a hj) (dupFamily_represented hF a l j) Represented.zero,
      lieMap_zero, LinearMap.zero_apply, smul_zero]
  · exact fun hl => absurd (Finset.mem_univ l) hl

/-- Tangent positivity for a single factor at two points gives it for the diagonal family. -/
theorem tangentPositive_dupFamily {m : ℕ} {Y : Fin 1 → Set G.sch.left}
    {F : Fin m → Fin 1 → Fin 1 → (G.Point k →+ G.Point k)} (hF : ∀ a l j, Represented (F a l j))
    {y : Fin 2 → G.Point k} {q : Fin m → ℝ}
    (h : ∀ l, TangentPositive Y F hF (fun _ => y l) q) :
    TangentPositive (fun _ => Y 0) (dupFamily F) (dupFamily_represented hF) y q := by
  intro Z hZ
  choose z hz hinj using fun l => h l (fun _ => Z l) fun j => by
    rw [Subsingleton.elim j 0]
    exact hZ l
  refine ⟨fun l => z l 0, fun l => hz l 0, fun v hv hv0 => funext fun l => ?_⟩
  refine congrFun (hinj l (fun _ => v l) (fun j => ?_) (funext fun j => ?_)) 0
  · rw [Subsingleton.elim j 0]
    exact hv l
  · rw [Subsingleton.elim j 0, ← lieMatrix_dupFamily hF q v l (fun _ => v l) rfl, hv0]
    rfl

end Duplication

/-- A neighborhood of a real vector contains a closed rational box around it. -/
theorem exists_box {m : ℕ} {w : Fin m → ℝ} {p : (Fin m → ℝ) → Prop} (hp : ∀ᶠ g in 𝓝 w, p g) :
    ∃ lo hi : Fin m → ℚ, (∀ᶠ g in 𝓝 w, InBox lo hi g) ∧ ∀ g, InBox lo hi g → p g := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hp
  choose lo hlo hlo' using fun a => exists_rat_btwn (sub_lt_self (w a) hε)
  choose hi hhi hhi' using fun a => exists_rat_btwn (lt_add_of_pos_right (w a) hε)
  refine ⟨lo, hi, Filter.eventually_all.mpr fun a =>
    (continuous_apply a).continuousAt.eventually (Icc_mem_nhds (hlo' a) (hhi a)),
    fun g hg => hball ((dist_pi_lt_iff hε).mpr fun a => ?_)⟩
  have := hg a
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hlo a, hhi' a]

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- **Uniform lower bound for rational homomorphisms near the limit**, §4, `thm:all-high`
(`04-high.tex`, lines 193–436). The hypothesis `hexcl` is the projection exclusion
`eq:excluded-tangent-configuration`. -/
theorem exists_eventually_le_sum_norm [Algebra k ℂ] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (h : G.Point k →+ V) (hh : IsHeightNorm h) {s m : ℕ} [Nonempty (Fin s)]
    (Y : Fin s → Set G.sch.left) (hYc : ∀ l, IsClosed (Y l)) (hYi : ∀ l, IsIrreducible (Y l))
    (y : ℕ → Fin s → G.Point k) (hy : ∀ i l, image (y i l) ∈ Y l)
    (R : ℕ → Fin s → ℝ) (hR : ∀ i l, 1 ≤ R i l)
    (hbound : ∀ l, ∃ C : ℝ, ∀ᶠ i in atTop, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C)
    (hsep : ∀ j l, j < l → Tendsto (fun i => R i j / R i l) atTop (𝓝 0))
    (hgrow : ∀ l, Tendsto (fun i => R i l) atTop atTop)
    (hlower : ∀ l, ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ ‖(R i l)⁻¹ • h (y i l)‖)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k)) (hF : ∀ a l j, Represented (F a l j))
    (w : Fin m → ℝ)
    (hexcl : DirectionExclusion (@lieMap k _ G G _) Y y F hF w) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ q : Fin m → ℝ in 𝓝 w, (∀ a, ∃ b : ℚ, q a = (b : ℝ)) →
      ∀ᶠ i in atTop, c ≤ ∑ l, ‖∑ a, ∑ j, q a • ((R i j)⁻¹ • h (F a l j (y i j)))‖ := by
  -- Bounds for the normalized heights which are uniform in the factors.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ᶠ i in atTop, ∀ l, ‖(R i l)⁻¹ • h (y i l)‖ ≤ C := by
    choose C hC using hbound
    refine ⟨∑ l, |C l|, Filter.eventually_all.mpr fun l => (hC l).mono fun i hi => ?_⟩
    exact hi.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun l => |C l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)))
  obtain ⟨κ, hκ0, hκ⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ i in atTop, ∀ l, κ ≤ ‖(R i l)⁻¹ • h (y i l)‖ := by
    choose c hc0 hc using hlower
    refine ⟨Finset.univ.inf' Finset.univ_nonempty c,
      (Finset.lt_inf'_iff _).mpr fun l _ => hc0 l,
      Filter.eventually_all.mpr fun l => (hc l).mono fun i hi => ?_⟩
    exact (Finset.inf'_le _ (Finset.mem_univ l)).trans hi
  -- Tangent positivity on a rational box around the limit.
  obtain ⟨p₁, hp₁, p₂, hp₂, hp⟩ := Filter.eventually_prod_iff.mp
    (eventually_tangentPositive Y hYc hYi y F hF w hexcl)
  obtain ⟨lo, hi, hbox, hboxp⟩ := exists_box hp₁
  have hpos : ∀ᶠ i in atTop, ∀ g : Fin m → ℝ, InBox lo hi g → TangentPositive Y F hF (y i) g :=
    hp₂.mono fun i hi g hg => hp (hboxp g hg) hi
  by_cases hs : 2 ≤ s
  · obtain ⟨c₁, hc₁, hineq⟩ := exists_heightInequality h hh hs Y hYc hYi F hF lo hi
    obtain ⟨c, hc, hmain⟩ := exists_le_sum_norm h hh Y F hF lo hi hc₁ hineq hκ0 C
    exact ⟨c, hc, hbox.mono fun q hq hrat =>
      hmain q hrat hq y R hy hR hC hκ hsep hgrow hpos⟩
  -- One factor: duplicate it along a violating subsequence.
  obtain rfl : s = 1 := by
    have : 0 < s := Fin.pos_iff_nonempty.mpr inferInstance
    omega
  obtain ⟨c₁, hc₁, hineq⟩ := exists_heightInequality h hh le_rfl (fun _ : Fin 2 => Y 0)
    (fun _ => hYc 0) (fun _ => hYi 0) (dupFamily F) (dupFamily_represented hF) lo hi
  obtain ⟨c, hc, hmain⟩ := exists_le_sum_norm h hh _ _ _ lo hi hc₁ hineq hκ0 C
  refine ⟨c / 2, by positivity, hbox.mono fun q hq hrat => ?_⟩
  by_contra hnot
  obtain ⟨n, hn, hbad⟩ := Filter.extraction_of_frequently_atTop (Filter.not_eventually.mp hnot)
  -- The second copy uses a later term of the subsequence, with a much larger scale.
  have hfast (i : ℕ) : ∃ j, i ≤ j ∧ (i + 1) * R (n i) 0 ≤ R (n j) 0 :=
    ((Filter.eventually_ge_atTop i).and
      (((hgrow 0).comp hn.tendsto_atTop).eventually_ge_atTop _)).exists
  choose φ hφ hφR using hfast
  let t (l : Fin 2) (i : ℕ) : ℕ := if l = 0 then n i else n (φ i)
  have ht (l : Fin 2) : Tendsto (t l) atTop atTop := by
    by_cases hl : l = 0
    · simpa only [t, ite_eq_left hl] using hn.tendsto_atTop
    · rw [show t l = n ∘ φ from funext fun i => ite_eq_right hl]
      exact hn.tendsto_atTop.comp (Filter.tendsto_atTop_mono hφ Filter.tendsto_id)
  have hbad' (l : Fin 2) (i : ℕ) :
      ‖∑ a, q a • ((R (t l i) 0)⁻¹ • h (F a 0 0 (y (t l i) 0)))‖ < c / 2 := by
    have key (i : ℕ) : ‖∑ a, q a • ((R (n i) 0)⁻¹ • h (F a 0 0 (y (n i) 0)))‖ < c / 2 := by
      have := hbad i
      simpa only [Fin.sum_univ_one, not_le] using this
    by_cases hl : l = 0
    · simpa only [t, ite_eq_left hl] using key i
    · simpa only [t, ite_eq_right hl] using key (φ i)
  have hsep' (j l : Fin 2) (hjl : j < l) :
      Tendsto (fun i => R (t j i) 0 / R (t l i) 0) atTop (𝓝 0) := by
    have hj : j = 0 := by omega
    have hl : l ≠ 0 := by omega
    simp only [t, ite_eq_left hj, ite_eq_right hl]
    refine squeeze_zero (fun i => div_nonneg (zero_le_one.trans (hR _ _))
      (zero_le_one.trans (hR _ _))) (fun i => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [div_le_div_iff₀ (one_pos.trans_le (hR _ _)) (by positivity)]
    linarith [hφR i]
  have hfinal := hmain q hrat hq (fun i l => y (t l i) 0) (fun i l => R (t l i) 0)
    (fun i l => hy _ 0) (fun i l => hR _ 0)
    (Filter.eventually_all.mpr fun l => ((ht l).eventually hC).mono fun i hi => hi 0)
    (Filter.eventually_all.mpr fun l => ((ht l).eventually hκ).mono fun i hi => hi 0)
    hsep' (fun l => (hgrow 0).comp (ht l)) (by
      have h1 := Filter.eventually_all.mpr fun l => (ht l).eventually hpos
      refine h1.mono fun i hi g hg => tangentPositive_dupFamily hF fun l => ?_
      have h2 : (fun _ : Fin 1 => y (t l i) 0) = y (t l i) :=
        funext fun j => by rw [Subsingleton.elim j 0]
      rw [h2]
      exact hi l g hg)
  obtain ⟨i, hi⟩ := hfinal.exists
  simp only [dupFamily_sum h F q (fun j => (R (t j i) 0)⁻¹) fun j => y (t j i) 0] at hi
  rw [Fin.sum_univ_two] at hi
  linarith [hbad' 0 i, hbad' 1 i]

end SectionConjecture.Phase2.AllHigh
