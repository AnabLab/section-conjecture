import SectionConjecture.Phase2.CollarSplit
import SectionConjecture.Phase2.NodeDensity
import SectionConjecture.Phase2.CollarBound
import SectionConjecture.Phase2.CollarGauge

/-!
# From one split factor to a uniform root

In §3 of *The p-adic section conjecture*, use a single factor of degree
equal to a common multiple of the ramification indices. Splitting over
the completion in the collar norm recovers a root that can be approximated
uniformly by regular functions.
-/

namespace SectionConjecture.Phase2

open UniformSpace Polynomial

/-- At rank one, the powers of a topologically nilpotent element
clear the denominator of any element. -/
theorem exists_mul_pow_mem_of_isCoatom {M : Type*} [Field M]
    {V : ValuationSubring M} (hV : IsCoatom V) {p : M} (hp : p⁻¹ ∉ V) (x : M) :
    ∃ n : ℕ, p ^ n * x ∈ V := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, by rw [mul_zero]; exact V.zero_mem⟩
  have hn : ¬ ∀ n : ℕ, x⁻¹ * (p⁻¹) ^ (n + 1) ∈ V :=
    fun h ↦ hp (mem_of_forall_mul_pow_mem hV (inv_ne_zero hx) h)
  obtain ⟨n, hn⟩ := not_forall.mp hn
  refine ⟨n + 1, ?_⟩
  simpa only [mul_inv_rev, inv_pow, inv_inv] using (V.mem_or_inv_mem _).resolve_left hn

/-- On a completely split factor of the overlap, the tautological
root evaluates to a root in the base ring (§3, `prop:patching`). -/
theorem exists_root_of_split_factor {A C₀ : Type*} [CommRing A] [Field C₀] (m : ℕ) (u : A)
    (e : (∀ _ : Fin 1, AdjoinRoot ((X : A[X]) ^ m - C u)) ≃ₐ[A]
      ((Σ _ : Fin 1, rootsOfUnity m C₀) → A)) : ∃ z : A, z ^ m = u := by
  let f := (X : A[X]) ^ m - C u
  let r : (∀ _ : Fin 1, AdjoinRoot f) := fun _ ↦ AdjoinRoot.root f
  have hr : r ^ m = algebraMap A _ u := by
    funext i
    change AdjoinRoot.root f ^ m = algebraMap A (AdjoinRoot f) u
    have h : aeval (AdjoinRoot.root f) f = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    unfold f at h ⊢
    rw [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h
    exact h
  let i : Σ _ : Fin 1, rootsOfUnity m C₀ := ⟨0, 1⟩
  refine ⟨e r i, ?_⟩
  have he := congrArg e hr
  rw [map_pow, e.commutes] at he
  exact congrFun he i

/-- Complete a ring in a given ring norm. -/
theorem exists_dense_completion {R : Type} [CommRing R] (N : RingNorm R) :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : CompleteSpace A) (f : R →+* A),
      DenseRange f ∧ ∀ x, ‖f x‖ = N x := by
  let : NormedCommRing R := { N.toNormedRing, (inferInstance : CommRing R) with }
  exact ⟨Completion R, inferInstance, inferInstance, Completion.coeRingHom,
    Completion.denseRange_coe, fun x ↦ Completion.norm_coe x⟩

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- The rank-one points on a closed collar of the parameter `t`. -/
def collarValuations (p : ℕ) (W : ValuationSubring (Ω F)) (t : K₀) (a b : ℕ) :
    Set (ValuationSubring (Ω F)) :=
  {V | IsCoatom V ∧ (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) ∧
    V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ∧
    V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ a}

/-- The single-factor splitting criterion implies the uniform root
approximation in §3 of *The p-adic section conjecture*. Apply the splitting
to the completion of the regular functions in the collar norm, evaluate
the tautological root on one sheet, and approximate it in that norm. -/
theorem SplitsOnCollar.hasCollarRoot {p m N : ℕ} [Fact p.Prime]
    {W : ValuationSubring (Ω F)} {D : IntermediateField K₀ (Ω F)} {t : K₀}
    (h : SplitsOnCollar p W D t N (fun _ : Fin 1 ↦ m))
    (hF : IsCurveFunctionField k F) (hp : (p : Ω F)⁻¹ ∉ W) (hr : IsCoatom W) :
    HasCollarRoot p W D t m N := by
  obtain ⟨ht, a, b, ha, hab, hs⟩ := h
  by_cases hS : (collarValuations p W t a b).Nonempty
  · let : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    let S := collarValuations p W t a b
    have hpS (V) (hV : V ∈ S) : (p : Ω F)⁻¹ ∉ V :=
      fun h ↦ hp ((hV.2.1 (p : Kbar k F)⁻¹).mp h)
    have hbnd (x : collarRing D t) : ∃ n : ℕ, ∀ V ∈ S, (p : Ω F) ^ n * (x : Ω F) ∈ V := by
      obtain ⟨n, hn⟩ := exists_uniform_pow_mul_mem hF
        (a := a) (b := b) W hp (fun c ↦ exists_mul_pow_mem_of_isCoatom hr hp c) x
      exact ⟨n, fun V hV ↦ hn V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2⟩
    obtain ⟨L, hL⟩ := exists_ringNorm_iff_valuation_bounds (collarRing D t) S hS p hpS hbnd
      (fun V hV ↦ exists_mul_pow_mem_of_isCoatom hV.1 (hpS V hV))
    have hball (x : collarRing D t) (n : ℕ) :
        L x ≤ (1 / (p : ℝ)) ^ n ↔ ∀ V ∈ S, V.valuation (x : Ω F) ≤ V.valuation (p : Ω F) ^ n := by
      simpa only [one_div, zpow_neg, zpow_natCast, neg_neg, inv_pow] using hL x (-(n : ℤ))
    obtain ⟨A, _, _, f, hd, hn⟩ := exists_dense_completion L
    let i : Kbar k F →+* collarRing D t :=
      (algebraMap (Kbar k F) (Ω F)).codRestrict (collarRing D t) fun c ↦
        ⟨D.algebraMap_mem ⟨c, IntermediateField.subset_adjoin F _ c.property⟩,
          fun P V hv _ ↦ coe_mem_of_liesOver hv c⟩
    let : Algebra (Kbar k F) A := (f.comp i).toAlgebra
    let : CharZero (Kbar k F) :=
      charZero_of_injective_algebraMap (algebraMap k (Kbar k F)).injective
    let : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
    obtain ⟨e⟩ := hs (Kbar k F) A f (fun x n hx ↦ by
      rw [hn]
      exact (hball x n).mpr (fun V hV ↦ hx V hV.1 hV.2.1 hV.2.2.1 hV.2.2.2))
    let u : collarRing D t := collarUnit D t ht
    obtain ⟨z, hz⟩ := exists_root_of_split_factor m (f u) e
    refine HasCollarRoot.of_denseRange ha hab (collarRing D t).subtype
      (fun x ↦ x.property.1) (fun P V hV hval x ↦ x.property.2 P V hV hval) f hd
      (ρ := 1 / (p : ℝ)) (one_div_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)) ?_
      (s := u) rfl hz
    intro V hv hcV hb ht' x n hx
    rw [hn] at hx
    exact (hball x n).mp hx V ⟨hv, hcV, hb, ht'⟩
  · exact ⟨a, b, ha, hab, fun _ ↦ 0, fun _ ↦ D.zero_mem, fun _ V _ _ _ ↦ V.zero_mem,
      fun V hv hc hb ht' ↦ (hS ⟨V, hv, hc, hb, ht'⟩).elim⟩
