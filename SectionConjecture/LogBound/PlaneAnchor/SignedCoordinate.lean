import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import SectionConjecture.LogBound.PlaneAnchor.FermatNode
import SectionConjecture.LogBound.PlaneAnchor.SignedLift

/-!
# A local coordinate with the sign of the vanishing cycle

Prefix III of the log bound. Apply the same coordinate to the two
summands on the nodal member of the deformed Fermat pencil.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Filter Topology

namespace SignedCoordinate

open Asymptotics

/-- The product rule for strict derivatives of complex functions. -/
private lemma strict_mul {f g : ℂ → ℂ} {f' g' x : ℂ} (hf : HasStrictDerivAt f f' x)
    (hg : HasStrictDerivAt g g' x) :
    HasStrictDerivAt (fun y => f y * g y) (f' * g x + f x * g') x := by
  have cf : Tendsto (fun p : ℂ × ℂ => f p.2) (𝓝 (x, x)) (𝓝 (f x)) :=
    hf.hasDerivAt.continuousAt.tendsto.comp (continuous_snd.tendsto (x, x))
  have cg : Tendsto (fun p : ℂ × ℂ => g p.1) (𝓝 (x, x)) (𝓝 (g x)) :=
    hg.hasDerivAt.continuousAt.tendsto.comp (continuous_fst.tendsto (x, x))
  have df : Tendsto (fun p : ℂ × ℂ => g' * (f p.2 - f x)) (𝓝 (x, x)) (𝓝 0) := by
    have h := (cf.sub_const (f x)).const_mul g'
    rwa [sub_self, mul_zero] at h
  have dg : Tendsto (fun p : ℂ × ℂ => f' * (g p.1 - g x)) (𝓝 (x, x)) (𝓝 0) := by
    have h := (cg.sub_const (g x)).const_mul f'
    rwa [sub_self, mul_zero] at h
  have t1 := (hasDerivAtFilter_iff_isLittleO.mp hf).mul_isBigO (cg.isBigO_one ℂ)
  have t2 := (isBigO_refl (fun p : ℂ × ℂ => p.1 - p.2) (𝓝 (x, x))).mul_isLittleO
    ((isLittleO_one_iff ℂ).mpr dg)
  have t3 := (cf.isBigO_one ℂ).mul_isLittleO (hasDerivAtFilter_iff_isLittleO.mp hg)
  have t4 := (isBigO_refl (fun p : ℂ × ℂ => p.1 - p.2) (𝓝 (x, x))).mul_isLittleO
    ((isLittleO_one_iff ℂ).mpr df)
  simp only [mul_one, one_mul] at t1 t2 t3 t4
  refine hasDerivAtFilter_iff_isLittleO.mpr
    ((((t1.add t2).add t3).add t4).congr_left fun p => ?_)
  simp only [smul_eq_mul]
  ring

/-- The cofactor of the double root: `deform n a x = (x - a) ^ 2 * cofactor a n x`. -/
private noncomputable def cofactor (a : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n + 1, x => x * cofactor a n x + n * a ^ (n - 1)

private lemma cofactor_succ (a x : ℂ) (n : ℕ) :
    cofactor a (n + 1) x = x * cofactor a n x + n * a ^ (n - 1) := rfl

private lemma deform_eq (a x : ℂ) : ∀ n : ℕ, deform n a x = (x - a) ^ 2 * cofactor a n x
  | 0 => by simp [deform, cofactor]
  | 1 => by simp [deform, cofactor]
  | n + 2 => by
    have h : deform (n + 2) a x = x * deform (n + 1) a x + (n + 1) * a ^ n * (x - a) ^ 2 := by
      simp only [deform]
      rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
      push_cast
      ring
    rw [h, deform_eq a x (n + 1)]
    change _ = (x - a) ^ 2 * (x * cofactor a (n + 1) x + ((n + 1 : ℕ) : ℂ) * a ^ (n + 1 - 1))
    rw [cofactor_succ, show n + 1 - 1 = n by omega]
    push_cast
    ring

private lemma two_mul_cofactor (a : ℂ) :
    ∀ n : ℕ, 2 * cofactor a (n + 2) a = (n + 2) * (n + 1) * a ^ n
  | 0 => by
    simp [cofactor]
  | n + 1 => by
    have h := two_mul_cofactor a n
    rw [show n + 1 + 2 = n + 2 + 1 from rfl, cofactor_succ, mul_add, ← mul_assoc, mul_comm 2 a,
      mul_assoc, h, show n + 2 - 1 = n + 1 by omega]
    push_cast
    ring

private lemma hasStrictDerivAt_cofactor (a x : ℂ) :
    ∀ n : ℕ, ∃ D, HasStrictDerivAt (cofactor a n) D x
  | 0 => ⟨0, hasStrictDerivAt_const x 0⟩
  | n + 1 => by
    obtain ⟨D, hD⟩ := hasStrictDerivAt_cofactor a x n
    exact ⟨_, (strict_mul (hasStrictDerivAt_id x) hD).add_const _⟩

/-- A function vanishing at `a` with nonzero strict derivative there, whose square is
`deform d a` near `a`. -/
private lemma exists_root {d : ℕ} (hd : 3 ≤ d) {a : ℂ} (ha : a ^ d = -1) :
    ∃ S : ℂ → ℂ, ∃ D : ℂ, D ≠ 0 ∧ HasStrictDerivAt S D a ∧ S a = 0 ∧
      ∀ᶠ x in 𝓝 a, S x ^ 2 = deform d a x := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp [zero_pow (by omega : d ≠ 0)] at ha
  have hc : cofactor a d a ≠ 0 := by
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    intro h
    have h2 := two_mul_cofactor a n
    rw [h, mul_zero] at h2
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero n ha0) h2.symm
    · exact_mod_cast (by omega : n + 2 ≠ 0)
    · exact_mod_cast (by omega : n + 1 ≠ 0)
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b * b = cofactor a d a :=
    ⟨cofactor a d a ^ ((2 : ℕ) : ℂ)⁻¹, by
      rw [← sq]
      exact Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hc (by simpa using hb.symm)
  have hsq : HasStrictDerivAt (fun w : ℂ => w * w) (1 * b + b * 1) b :=
    strict_mul (hasStrictDerivAt_id b) (hasStrictDerivAt_id b)
  have h2b : 1 * b + b * 1 ≠ 0 := by
    rw [one_mul, mul_one, ← two_mul]
    exact mul_ne_zero two_ne_zero hb0
  set R := hsq.localInverse (fun w : ℂ => w * w) (1 * b + b * 1) b h2b
  have hR : HasStrictDerivAt R (1 * b + b * 1)⁻¹ (cofactor a d a) := by
    have h := hsq.to_localInverse h2b
    rwa [hb] at h
  have hRR : ∀ᶠ y in 𝓝 (cofactor a d a), R y * R y = y := by
    have h := hsq.eventually_right_inverse h2b
    rwa [hb] at h
  obtain ⟨D₀, hQ⟩ := hasStrictDerivAt_cofactor a a d
  have hRsq : ∀ᶠ x in 𝓝 a, R (cofactor a d x) * R (cofactor a d x) = cofactor a d x :=
    hQ.hasDerivAt.continuousAt.tendsto.eventually hRR
  refine ⟨fun x => (x - a) * R (cofactor a d x),
    1 * R (cofactor a d a) + (a - a) * ((1 * b + b * 1)⁻¹ * D₀), ?_,
    strict_mul ((hasStrictDerivAt_id a).sub_const a) (hR.comp a hQ), by simp,
    hRsq.mono fun x hx => ?_⟩
  · rw [sub_self, zero_mul, add_zero, one_mul]
    intro h
    have h' := hRR.self_of_nhds
    rw [h, mul_zero] at h'
    exact hc h'.symm
  · rw [deform_eq a x d]
    linear_combination (x - a) ^ 2 * hx

/-- The inverse function theorem turns such a root into a chart. -/
private lemma chart_of {d : ℕ} {a : ℂ} {S : ℂ → ℂ} {D : ℂ} (hD : D ≠ 0)
    (hS : HasStrictDerivAt S D a)
    (hsq : ∀ᶠ x in 𝓝 a, S x ^ 2 = deform d a x) :
    ∃ u : OpenPartialHomeomorph ℂ ℂ, a ∈ u.source ∧ ⇑u = S ∧
      ∀ x ∈ u.source, u x ^ 2 = deform d a x := by
  obtain ⟨s, has, hso, hap⟩ := (hS.hasStrictFDerivAt_equiv hD).approximates_deriv_on_open_nhds
  obtain ⟨t, ht, hto, hat⟩ := eventually_nhds_iff.mp hsq
  have hc := (ContinuousLinearEquiv.subsingleton_or_nnnorm_symm_pos
    (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 D hD))).imp id
    fun h => NNReal.half_lt_self (ne_of_gt (inv_pos.2 h))
  exact ⟨(hap.mono_set Set.inter_subset_left).toOpenPartialHomeomorph S (s ∩ t) hc
    (hso.inter hto), show a ∈ s ∩ t from ⟨has, hat⟩, rfl,
    fun x hx => ht x (show x ∈ s ∩ t from hx).2⟩

end SignedCoordinate

open SignedCoordinate in
/-- The initial choice of square root in the local coordinate can be made
to agree with the prescribed continuous lift on both sides of zero. -/
theorem signed_coordinate {d : ℕ} (hd : 3 ≤ d) {a : ℂ} (ha : a ^ d = -1)
    (p : ℝ → ℂ) (hc : Continuous p) (hi : Function.Injective p) (hp : p 0 = a)
    (he : ∀ t, deform d a (p t) = (t : ℂ) ^ 2) :
    ∃ u : OpenPartialHomeomorph ℂ ℂ, a ∈ u.source ∧ u a = 0 ∧
      (∀ x ∈ u.source, (u x) ^ 2 = deform d a x) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), u (p t) = (t : ℂ)) := by
  obtain ⟨S, D, hD, hS, hS0, hSsq⟩ := exists_root hd ha
  obtain ⟨u, hau, hu, hsq⟩ := chart_of hD hS hSsq
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (u.open_source.preimage hc) 0 (by simpa [hp] using hau)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hcont : ContinuousOn (fun t => u (p t)) (Set.Ioo (-ε) ε) :=
    u.continuousOn.comp hc.continuousOn hball
  have side : ∀ S : Set ℝ, S ⊆ Set.Ioo (-ε) ε → IsPreconnected S → (∀ t ∈ S, t ≠ 0) →
      (∀ t ∈ S, u (p t) = t) ∨ (∀ t ∈ S, u (p t) = -t) := by
    intro S hS hSc hS0
    exact hSc.eq_or_eq_neg_of_sq_eq (hcont.mono hS) (by fun_prop)
      (fun t ht => (hsq _ (hball (hS ht))).trans (he t))
      (fun ht => by exact_mod_cast hS0 _ ht)
  have bad : ∀ t ∈ Set.Ioo 0 ε, u (p t) ≠ u (p (-t)) := by
    intro t ht h
    have := hi (u.injOn (hball ⟨by linarith [ht.1], ht.2⟩)
      (hball ⟨by linarith [ht.2], by linarith [ht.1]⟩) h)
    linarith [ht.1]
  have ht₀ : ε / 2 ∈ Set.Ioo 0 ε := ⟨by linarith, by linarith⟩
  have ht₀' : -(ε / 2) ∈ Set.Ioo (-ε) 0 := ⟨by linarith, by linarith⟩
  have hsub₁ : Set.Ioo 0 ε ⊆ Set.Ioo (-ε) ε := Set.Ioo_subset_Ioo_left (by linarith)
  have hsub₂ : Set.Ioo (-ε) 0 ⊆ Set.Ioo (-ε) ε := Set.Ioo_subset_Ioo_right hε.le
  have hpa : u (p 0) = 0 := by rw [hp, hu, hS0]
  have glue : ∀ σ : ℂ, (∀ t ∈ Set.Ioo 0 ε, u (p t) = σ * t) →
      (∀ t ∈ Set.Ioo (-ε) 0, u (p t) = σ * t) → ∀ t ∈ Set.Ioo (-ε) ε, u (p t) = σ * t := by
    intro σ h₁ h₂ t ht
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact h₂ t ⟨ht.1, h⟩
    · simp [hpa]
    · exact h₁ t ⟨h, ht.2⟩
  have key : (∀ t ∈ Set.Ioo (-ε) ε, u (p t) = 1 * t) ∨
      (∀ t ∈ Set.Ioo (-ε) ε, u (p t) = -1 * t) := by
    rcases side _ hsub₁ isPreconnected_Ioo (fun t ht => ht.1.ne') with hpos | hpos <;>
      rcases side _ hsub₂ isPreconnected_Ioo (fun t ht => ht.2.ne) with hneg | hneg
    · exact Or.inl (glue 1 (fun t ht => by simp [hpos t ht]) fun t ht => by simp [hneg t ht])
    · exact absurd (by rw [hpos _ ht₀, hneg _ ht₀']; push_cast; ring) (bad _ ht₀)
    · exact absurd (by rw [hpos _ ht₀, hneg _ ht₀']; push_cast; ring) (bad _ ht₀)
    · exact Or.inr (glue (-1) (fun t ht => by simp [hpos t ht]) fun t ht => by simp [hneg t ht])
  have hnhds : Set.Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  rcases key with h | h
  · exact ⟨u, hau, by rw [hu, hS0], hsq,
      eventually_of_mem hnhds fun t ht => by simpa using h t ht⟩
  · have hS' : HasStrictDerivAt (fun x => -1 * S x) (-1 * D) a :=
      (strict_mul (hasStrictDerivAt_const a (-1 : ℂ)) hS).congr_deriv (by ring)
    obtain ⟨v, hav, hv, hvsq⟩ := chart_of (neg_one_mul D ▸ neg_ne_zero.mpr hD) hS'
      (hSsq.mono fun x hx => by rw [← hx]; ring)
    refine ⟨v, hav, by rw [hv]; simp [hS0], hvsq, eventually_of_mem hnhds fun t ht => ?_⟩
    rw [hv]
    change -1 * S (p t) = t
    rw [← hu, h t ht]
    ring

end SectionConjecture.LogBound.PlaneAnchor.Fermat
