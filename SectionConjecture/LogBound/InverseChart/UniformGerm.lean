import SectionConjecture.LogBound.InverseChart.Quadratic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Algebraic.Defs

/-!
# Separation in the ordinary chart with a varying embedding

Trperiod 779–815 and trmark 119–141. The radius for recovering an
ordinary point from its parameters must be fixed before the sample
determines the embedding. Each individual coefficient has bounded
conjugates, so the quadratic remainder still gives a little-o estimate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InverseChart

noncomputable section

open Filter Topology Asymptotics

variable {k R σ K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [CommRing R] [Algebra k R] [NormedField K] [CharZero K]
  {q : R →ₐ[k] k} {u : σ → R}

section Families

variable {ι : Type} {l : Filter ι} {χ : ι → k →+* K} {x y : ι → R →+* K}

private theorem conjugate_bound (a : k) :
    (fun t => χ t a) =O[l] fun _ => (1 : ℝ) := by
  obtain ⟨P, hp, he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a
  obtain ⟨B, hB⟩ := ((P.rootSet_finite K).image (fun z => ‖z‖)).bddAbove
  refine IsBigO.of_bound B <| Eventually.of_forall fun t => ?_
  rw [norm_one, mul_one]
  refine hB ⟨χ t a, Polynomial.mem_rootSet.mpr ⟨hp, ?_⟩, rfl⟩
  change Polynomial.aeval ((χ t).toRatAlgHom a) P = 0
  rw [Polynomial.aeval_algHom_apply, he, map_zero]

variable (hu : Algebra.adjoin k (Set.range u) = ⊤)
  (ex : ∀ t, (x t).comp (algebraMap k R) = χ t)
  (ey : ∀ t, (y t).comp (algebraMap k R) = χ t)
  (hx : ∀ i, Tendsto (fun t => x t (u i) - χ t (q (u i))) l (𝓝 0))
  (hy : ∀ i, Tendsto (fun t => y t (u i) - χ t (q (u i))) l (𝓝 0))

include hu ex hx in
private theorem regular_bound (a : R) :
    (fun t => x t a) =O[l] fun _ => (1 : ℝ) := by
  have ha : a ∈ Algebra.adjoin k (Set.range u) := by simp [hu]
  induction ha using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨i, rfl⟩ := hr
    have h := isBigO_const_of_tendsto (hx i) (one_ne_zero (α := ℝ))
    exact (h.add (conjugate_bound (χ := χ) (q (u i)))).congr_left fun t => sub_add_cancel _ _
  | algebraMap r =>
    exact (conjugate_bound (χ := χ) r).congr_left fun t => (RingHom.congr_fun (ex t) r).symm
  | add a b _ _ ha hb => simpa only [map_add] using ha.add hb
  | mul a b _ _ ha hb => simpa only [map_mul, mul_one] using ha.mul hb

variable [Fintype σ]

private def gap (u : σ → R) (x y : ι → R →+* K) (t : ι) (i : σ) :=
  x t (u i) - y t (u i)

include hu ex ey hx hy in
private theorem regular_gap (a : R) :
    (fun t => x t a - y t a) =O[l] fun t => ‖gap u x y t‖ := by
  have ha : a ∈ Algebra.adjoin k (Set.range u) := by simp [hu]
  induction ha using Algebra.adjoin_induction with
  | mem r hr =>
    obtain ⟨i, rfl⟩ := hr
    refine IsBigO.of_bound' (Eventually.of_forall fun t => ?_)
    rw [norm_norm]
    exact norm_le_pi_norm (gap u x y t) i
  | algebraMap r =>
    refine IsBigO.of_bound' (Eventually.of_forall fun t => ?_)
    rw [show x t (algebraMap k R r) = y t (algebraMap k R r) from
      RingHom.congr_fun ((ex t).trans (ey t).symm) r, sub_self, norm_zero]
    exact norm_nonneg _
  | add a b _ _ ha hb =>
    simpa only [map_add, add_sub_add_comm] using ha.add hb
  | mul a b _ _ ha hb =>
    have h₁ := ha.mul (regular_bound hu ex hx b)
    have h₂ := (regular_bound hu ey hy a).mul hb
    simp only [mul_one] at h₁
    simp only [one_mul] at h₂
    refine (h₁.add h₂).congr_left fun t => ?_
    simp only [map_mul]; ring

include hu ex hx in
private theorem aug_small {a : R} (ha : a ∈ aug q) :
    Tendsto (fun t => x t a) l (𝓝 0) := by
  let z := fun t => (χ t).comp q.toRingHom
  have ez : ∀ t, (z t).comp (algebraMap k R) = χ t :=
    fun t => RingHom.ext fun c => congrArg (χ t) (q.commutes c)
  have hz : ∀ i, Tendsto (fun t => z t (u i) - χ t (q (u i))) l (𝓝 0) := by
    intro i
    simp [z]
    exact tendsto_const_nhds
  have h : Tendsto (gap u x z) l (𝓝 0) := tendsto_pi_nhds.mpr hx
  have h₀ := (regular_gap hu ex ez hx hz a).trans_tendsto
    (by simpa only [norm_zero] using h.norm)
  simpa only [z, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    show q a = 0 from ha, map_zero, sub_zero] using h₀

include hu ex ey hx hy in
private theorem quadratic_gap {a : R} (ha : a ∈ aug q ^ 2) :
    (fun t => x t a - y t a) =o[l] fun t => ‖gap u x y t‖ := by
  rw [sq] at ha
  refine Submodule.smul_induction_on ha ?_ ?_
  · intro a ha c hc
    have h₁ := (regular_gap hu ex ey hx hy a).mul_isLittleO
      ((isLittleO_one_iff ℝ).mpr (aug_small hu ex hx hc))
    have h₂ := ((isLittleO_one_iff ℝ).mpr (aug_small hu ey hy ha)).mul_isBigO
      (regular_gap hu ex ey hx hy c)
    simp only [mul_one] at h₁
    simp only [one_mul] at h₂
    refine (h₁.add h₂).congr_left fun t => ?_
    simp only [smul_eq_mul, map_mul]; ring
  · intro a c ha hc
    simpa only [map_add, add_sub_add_comm] using ha.add hc

include hu ex ey hx hy in
private theorem varying_eq (b : Parameters q u)
    (h : ∀ t i, x t (u (b.index i)) = y t (u (b.index i))) :
    ∀ᶠ t in l, x t = y t := by
  have he : gap u x y =o[l] fun t => ‖gap u x y t‖ := by
    refine isLittleO_pi.mpr fun i => ?_
    refine (quadratic_gap hu ex ey hx hy (b.rest_mem (u i))).congr_left fun t => ?_
    have e : ∀ c, x t (algebraMap k R c) = y t (algebraMap k R c) :=
      fun c => RingHom.congr_fun ((ex t).trans (ey t).symm) c
    simp only [gap, Parameters.rest, Parameters.coord, diff_val, map_sub, map_sum,
      Algebra.smul_def, map_mul, e, h]
    abel
  filter_upwards [he.bound (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  rw [norm_norm] at ht
  have e : gap u x y t = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (gap u x y t)])
  let := (χ t).toAlgebra
  let X : R →ₐ[k] K := ⟨x t, RingHom.congr_fun (ex t)⟩
  let Y : R →ₐ[k] K := ⟨y t, RingHom.congr_fun (ey t)⟩
  suffices X = Y from congrArg AlgHom.toRingHom this
  apply AlgHom.ext_of_adjoin_eq_top hu
  rintro _ ⟨i, rfl⟩
  exact sub_eq_zero.mp (congrFun e i)

end Families

/-- One positive separation radius works over every embedding into K.
Only the selected generator slots have to agree. -/
theorem Parameters.uniform_eq [Finite σ] (b : Parameters q u)
    (hu : Algebra.adjoin k (Set.range u) = ⊤) (K : Type) [NormedField K] [CharZero K] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (χ : k →+* K) (x y : R →+* K),
      x.comp (algebraMap k R) = χ → y.comp (algebraMap k R) = χ →
      (∀ i, ‖x (u i) - χ (q (u i))‖ ≤ ε) →
      (∀ i, ‖y (u i) - χ (q (u i))‖ ≤ ε) →
      (∀ j, x (u (b.index j)) = y (u (b.index j))) → x = y := by
  let := Fintype.ofFinite σ
  by_contra! h
  choose χ x y ex ey hx hy he hn using
    fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  have hs {f : ℕ → K} (hf : ∀ n, ‖f n‖ ≤ 1 / ((n : ℝ) + 1)) :
      Tendsto f atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hf tendsto_one_div_add_atTop_nhds_zero_nat)
  have hc := varying_eq hu ex ey (fun i => hs (fun n => hx n i))
    (fun i => hs (fun n => hy n i)) b he
  obtain ⟨n, e⟩ := hc.exists
  exact hn n e

end

end SectionConjecture.LogBound.InverseChart
