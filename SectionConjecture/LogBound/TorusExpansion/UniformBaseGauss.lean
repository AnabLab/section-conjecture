import OAI.NumberTheory.ShaAV.Analytic.Gauss
import OAI.NumberTheory.ShaAV.Analytic.Schwarz
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Polynomial.Roots

/-!
# Uniform analytic control on the principal open of the original base

Start with bounds on affine generators. Normalize the denominator to
have constant term one before applying the inverse estimate. One disc
works for all regular functions, although the bounds may depend on the
function.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open MvPowerSeries OAI.NumberTheory.RankCircuits.EC

variable {I k A σ : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    [CommRing A] [Algebra k A] {d : A} {u : σ → A} {r : ℝ}

private theorem uniform_constant (ψ : I → k →+* ℂ) (x : k) (r : ℝ) :
    ∃ B : ℝ, ∀ i, (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ : Unit => r) (C (ψ i x)) B := by
  obtain ⟨p, hp, he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x
  obtain ⟨B, hB⟩ := ((p.rootSet_finite ℂ).image (fun z => ‖z‖)).bddAbove
  refine ⟨B, fun i => ((World.inf (RingEquiv.refl ℂ)).gauss_C _ _).mono ?_⟩
  refine hB ⟨ψ i x, Polynomial.mem_rootSet.mpr ⟨hp, ?_⟩, rfl⟩
  change Polynomial.aeval ((ψ i).toRatAlgHom x) p = 0
  rw [Polynomial.aeval_algHom_apply, he, map_zero]

theorem uniform_shrink (f : I → PowerSeries ℂ) (hr : 0 < r)
    {B : ℝ} (bound : ∀ i, (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ => r) (f i) B)
    (hz : ∀ i, constantCoeff (f i) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∀ i, (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ => s) (f i) δ := by
  let b := max 1 B
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left ..)
  let a := min 1 (δ / b)
  have ha : 0 < a := lt_min zero_lt_one (div_pos hδ hb)
  have ha' : a ≤ 1 := min_le_left ..
  refine ⟨a * r, mul_pos ha hr, mul_le_of_le_one_left hr.le ha', fun i =>
    (((bound i).mono (le_max_right 1 B)).shrink (hz i) ha ha').mono ?_⟩
  exact (le_div_iff₀ hb).mp (min_le_right ..)

private theorem uniform_affine_gauss (gen : Algebra.adjoin k (Set.range u) = ⊤)
    (ψ : I → k →+* ℂ) (F : I → A →+* PowerSeries ℂ)
    (hc : ∀ i a, F i (algebraMap k A a) = C (ψ i a))
    {M : ℝ} (hu : ∀ i j, (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ => r) (F i (u j)) M) (a : A) :
    ∃ B : ℝ, ∀ i, (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ => r) (F i a) B := by
  have ha : a ∈ Algebra.adjoin k (Set.range u) := by rw [gen]; exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨j, rfl⟩ := h
    exact ⟨M, fun i => hu i j⟩
  | algebraMap x =>
    obtain ⟨B, b⟩ := uniform_constant ψ x r
    exact ⟨B, fun i => by rw [hc]; exact b i⟩
  | add a b _ _ ha hb =>
    obtain ⟨B, hB⟩ := ha
    obtain ⟨D, hD⟩ := hb
    exact ⟨B + D, fun i => by rw [map_add]; exact (hB i).add' (hD i)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨B, hB⟩ := ha
    obtain ⟨D, hD⟩ := hb
    exact ⟨B * D, fun i => by rw [map_mul]; exact (hB i).mul (hD i)⟩

set_option maxHeartbeats 400000 in
theorem uniform_base_gauss (gen : Algebra.adjoin k (Set.range u) = ⊤)
    (χ : A →ₐ[k] k) (hd : χ d ≠ 0) (ψ : I → k →+* ℂ)
    (F : I → Localization.Away d →+* PowerSeries ℂ)
    (hc : ∀ i a, F i ((algebraMap A (Localization.Away d)) (algebraMap k A a)) = C (ψ i a))
    (hz : ∀ i a, constantCoeff (F i ((algebraMap A (Localization.Away d)) a)) = ψ i (χ a))
    (hr : 0 < r) {M : ℝ} (hu : ∀ i j, (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ => r) (F i ((algebraMap A (Localization.Away d)) (u j))) M) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∀ z : Localization.Away d,
      ∃ B : ℝ, ∀ i, (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ => s) (F i z) B := by
  have aff (a : A) : ∃ B : ℝ, ∀ i, (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ => r) (F i ((algebraMap A (Localization.Away d)) a)) B :=
    uniform_affine_gauss gen ψ (fun i => (F i).comp (algebraMap A (Localization.Away d))) hc hu a
  let c := algebraMap k A (χ d)⁻¹
  let x (i : I) := F i ((algebraMap A (Localization.Away d)) (c * d))
  have one (i : I) : constantCoeff (x i) = 1 := by
    rw [show x i = F i ((algebraMap A (Localization.Away d)) (c * d)) from rfl, hz, map_mul,
      show χ c = (χ d)⁻¹ from χ.commutes _, inv_mul_cancel₀ hd, map_one]
  obtain ⟨B, hB⟩ := aff (c * d)
  have bd (i : I) : (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ => r) (x i - 1) (B + 1) :=
    (hB i).sub' ((World.inf (RingEquiv.refl ℂ)).gauss_one _)
  obtain ⟨s, hs, le, small⟩ := uniform_shrink (fun i => x i - 1) hr bd
    (fun i => by rw [map_sub, one, map_one, sub_self]) (by norm_num : (0 : ℝ) < 1 / 2)
  let v : Localization.Away d := IsLocalization.Away.invSelf d
  have hv : (algebraMap A (Localization.Away d)) d * v = 1 := IsLocalization.Away.mul_invSelf d
  obtain ⟨D, hD⟩ := aff c
  have inv (i : I) : F i v = (x i)⁻¹ * F i ((algebraMap A (Localization.Away d)) c) := by
    have eq : x i * F i v = F i ((algebraMap A (Localization.Away d)) c) := by
      change F i ((algebraMap A (Localization.Away d)) (c * d)) * F i v = _
      rw [← map_mul, map_mul (algebraMap A (Localization.Away d)), mul_assoc, hv, mul_one]
    rw [← eq, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ ((one i).trans_ne one_ne_zero), one_mul]
  have bv (i : I) : (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ => s) (F i v) ((1 - 1 / 2)⁻¹ * D) := by
    rw [inv]
    exact ((small i).inv_one (by norm_num)).mul ((hD i).restrict (fun _ => le))
  refine ⟨s, hs, le, fun z => ?_⟩
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj d z
  have eq : z = (algebraMap A (Localization.Away d)) a * v ^ n := by
    rw [← ha, mul_assoc, ← mul_pow, hv, one_pow, mul_one]
  obtain ⟨E, hE⟩ := aff a
  refine ⟨E * ((1 - 1 / 2)⁻¹ * D) ^ n, fun i => ?_⟩
  rw [eq, map_mul, map_pow]
  exact ((hE i).restrict (fun _ => le)).mul ((bv i).pow n)

set_option maxHeartbeats 400000 in
theorem uniform_base_tests {E : Type} [CommRing E]
    (ψ : I → k →+* ℂ) (χ : E →+* k) (F : I → E →+* PowerSeries ℂ)
    (hz : ∀ i a, constantCoeff (F i a) = ψ i (χ a)) (hr : 0 < r)
    (h : ∀ z, ∃ B : ℝ, ∀ i, (World.inf (RingEquiv.refl ℂ)).Gauss (fun _ => r) (F i z) B)
    (T : Finset E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∀ i t, t ∈ (World.inf (RingEquiv.refl ℂ)).disc (fun _ : Unit => s) →
      ∀ a ∈ T, dist ((World.inf (RingEquiv.refl ℂ)).sum (F i a) t) (ψ i (χ a)) < δ := by
  have each (a : E) : ∃ s : ℝ, 0 < s ∧ s ≤ r ∧ ∀ i t,
      t ∈ (World.inf (RingEquiv.refl ℂ)).disc (fun _ : Unit => s) → dist ((World.inf (RingEquiv.refl ℂ)).sum (F i a) t) (ψ i (χ a)) < δ := by
    obtain ⟨B, hB⟩ := h a
    obtain ⟨D, hD⟩ := uniform_constant ψ (χ a) r
    let g (i) := F i a - C (ψ i (χ a))
    have zero (i) : constantCoeff (g i) = 0 := by simp [g, hz]
    obtain ⟨s, hs, le, small⟩ := uniform_shrink g hr (fun i => (hB i).sub' (hD i)) zero hδ
    refine ⟨s, hs, le, fun i t ht => ?_⟩
    have lt := (small i).lt (zero i) hδ ht
    rw [dist_eq_norm, ← World.sum_sub_C (small i).converges ht]
    exact lt
  choose s pos _ near using fun a : ↥T => each a.val
  obtain ⟨ε, he, less⟩ := World.exists_pos_lt pos
  exact ⟨min r ε, lt_min hr he, min_le_left .., fun i t ht a ha =>
    near ⟨a,ha⟩ i t ((World.inf (RingEquiv.refl ℂ)).disc_mono (fun _ => (min_le_right r ε).trans (less ⟨a,ha⟩).le) ht)⟩

end SectionConjecture.LogBound.TorusExpansion
