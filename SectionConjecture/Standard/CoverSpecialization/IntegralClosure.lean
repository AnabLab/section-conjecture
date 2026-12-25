import SectionConjecture.Standard.CoverSpecialization.FreeAction
import SectionConjecture.Standard.CoverSpecialization.Inertia
import Mathlib.RingTheory.Smooth.IntegralClosure

/-!
# The integral closure of a smooth algebra in a torsor over its generic fibre

Let `W` be a valuation ring of an algebraically closed field `K`, `C` a smooth `W`-algebra,
`B = C ⊗ K` and `E` a finite étale Galois `B`-algebra with group `G` of order invertible in `W`.
Let `N` be the integral closure of `C` in `E`.

* `exists_notMem_forall_mem_span`: `G` acts freely on `N` around suitable primes over the closed
  point of `W`.
* `finite_and_etale_integralClosure`: if `G` acts freely on `N`, then `N` is finite étale over `C`.
-/

namespace SectionConjecture.Standard.CoverSpecialization

open TensorProduct

section

variable {W K C B E : Type*} [CommRing W] [Field K] [Algebra W K]
  [CommRing C] [Algebra W C] [CommRing B] [Algebra C B] [Algebra K B]
  [Algebra W B] [IsScalarTower W C B] [IsScalarTower W K B] [Algebra.IsPushout W C K B]

variable (W K C B) in
theorem injective_of_isPushout [IsFractionRing W K] [Module.Flat W C] :
    Function.Injective (algebraMap C B) := by
  have h : Function.Injective (Algebra.TensorProduct.includeLeft : C →ₐ[C] C ⊗[W] K) :=
    Algebra.TensorProduct.includeLeft_injective (IsFractionRing.injective W K)
  have := (Algebra.IsPushout.equiv W C K B).injective.comp h
  convert this using 1
  ext c
  simp [Algebra.IsPushout.equiv_tmul]

variable (W K) in
/-- A smooth algebra over a normal domain is integrally closed in its generic fibre. -/
theorem mem_range_of_isIntegral_isPushout [IsDomain W] [IsFractionRing W K]
    [IsIntegrallyClosed W] [Algebra.Smooth W C] {x : B} (hx : IsIntegral C x) :
    x ∈ (algebraMap C B).range := by
  let e := Algebra.IsPushout.equiv W C K B
  have hx' : IsIntegral C (e.symm x) := hx.map e.symm
  obtain ⟨y, hy⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := W) (S := C)
    (B := K)).2 ⟨e.symm x, hx'⟩
  suffices ∃ c : C, ((toIntegralClosure W C K y : integralClosure C (C ⊗[W] K)) : C ⊗[W] K) =
      c ⊗ₜ 1 by
    obtain ⟨c, hc⟩ := this
    refine ⟨c, ?_⟩
    rw [hy] at hc
    have := congrArg e hc
    simpa [e, Algebra.IsPushout.equiv_tmul] using this.symm
  clear hy
  induction y with
  | tmul c k =>
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp k.2
    refine ⟨w • c, ?_⟩
    simp [toIntegralClosure, ← hw, Algebra.algebraMap_eq_smul_one, smul_tmul]
  | add y y' h h' =>
    obtain ⟨c, hc⟩ := h
    obtain ⟨c', hc'⟩ := h'
    exact ⟨c + c', by rw [map_add, Subalgebra.coe_add, hc, hc', add_tmul]⟩

variable [CommRing E] [Algebra C E] [Algebra B E] [IsScalarTower C B E]
  {G : Type*} [Group G] [Finite G] [MulSemiringAction G E]

variable (W K) in
/-- If `G` acts freely on the integral closure, then this is finite étale. -/
theorem finite_and_etale_integralClosure [IsDomain W] [IsFractionRing W K]
    [IsIntegrallyClosed W] [Algebra.Smooth W C] [SMulCommClass G C E]
    (hBE : Function.Injective (algebraMap B E))
    (hinv : ∀ x : E, (∀ g : G, g • x = x) → x ∈ (algebraMap B E).range)
    (hfree : ∀ σ : G, σ ≠ 1 →
      Ideal.span (Set.range fun x : integralClosure C E ↦ σ • x - x) = ⊤) :
    Module.Finite C (integralClosure C E) ∧ Algebra.Etale C (integralClosure C E) := by
  have hCB := injective_of_isPushout W K C B
  have hCE : Function.Injective (algebraMap C E) := by
    rw [IsScalarTower.algebraMap_eq C B E]
    exact hBE.comp hCB
  have : FaithfulSMul C (integralClosure C E) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact fun x y h ↦ hCE (congrArg Subtype.val h)
  refine finite_and_etale_of_free (fun x hx ↦ ?_) hfree
  obtain ⟨b, hb⟩ := hinv x fun g ↦ congrArg Subtype.val (hx g)
  have hb' : IsIntegral C b := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom C B E) hBE]
    change IsIntegral C (algebraMap B E b)
    rw [hb]
    exact x.2
  obtain ⟨c, rfl⟩ := mem_range_of_isIntegral_isPushout W K hb'
  exact ⟨c, Subtype.ext ((IsScalarTower.algebraMap_apply C B E c).trans hb)⟩

/-- `G` acts freely on the integral closure around `ξ`. -/
theorem exists_notMem_forall_mem_span [IsDomain W] [ValuationRing W] [IsFractionRing W K]
    [IsAlgClosed K] [Module.Flat W C] [SMulCommClass G C E] [SMulCommClass G B E]
    [Algebra.IsIntegral B E]
    (hBE : Function.Injective (algebraMap B E)) (hG : IsUnit (Nat.card G : W))
    (hfree : ∀ σ : G, σ ≠ 1 → Ideal.span (Set.range fun x : E ↦ σ • x - x) = ⊤)
    (ξ : Ideal C) [ξ.IsPrime]
    (hval : ∀ c : C, (∀ s ∉ ξ, s * c ≠ 0) →
      ∃ s ∉ ξ, ∃ t ∉ ξ, ∃ w : W, s * c = t * algebraMap W C w) :
    ∃ s ∉ ξ, ∀ σ : G, σ ≠ 1 → algebraMap C (integralClosure C E) s ∈
      Ideal.span (Set.range fun x : integralClosure C E ↦ σ • x - x) := by
  classical
  let _ : Algebra W E := ((algebraMap C E).comp (algebraMap W C)).toAlgebra
  let _ : Algebra K E := ((algebraMap B E).comp (algebraMap K B)).toAlgebra
  have : IsScalarTower W C E := .of_algebraMap_eq' rfl
  have : IsScalarTower K B E := .of_algebraMap_eq' rfl
  have : IsScalarTower W K E := .of_algebraMap_eq fun w ↦ by
    rw [IsScalarTower.algebraMap_apply W C E, IsScalarTower.algebraMap_apply C B E,
      IsScalarTower.algebraMap_apply K B E, ← IsScalarTower.algebraMap_apply W C B,
      ← IsScalarTower.algebraMap_apply W K B]
  have : SMulCommClass G K E := ⟨fun g k x ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', IsScalarTower.algebraMap_apply K B E,
      smul_algebraMap]⟩
  have hCB := injective_of_isPushout W K C B
  have hCE : Function.Injective (algebraMap C E) := by
    rw [IsScalarTower.algebraMap_eq C B E]
    exact hBE.comp hCB
  have : IsLocalization (Algebra.algebraMapSubmonoid C (nonZeroDivisors W)) B :=
    (Algebra.isLocalization_iff_isPushout (nonZeroDivisors W) K).mpr
      inferInstance
  have hint (z : E) : ∃ w : W, w ≠ 0 ∧ IsIntegral C (algebraMap W E w * z) := by
    obtain ⟨⟨_, w, hw, rfl⟩, h⟩ := (Algebra.IsIntegral.isIntegral (R := B) z
      ).exists_multiple_integral_of_isLocalization
          (Algebra.algebraMapSubmonoid C (nonZeroDivisors W))
    refine ⟨w, nonZeroDivisors.ne_zero hw, ?_⟩
    rw [Submonoid.smul_def, Algebra.smul_def, ← IsScalarTower.algebraMap_apply W C E] at h
    exact h
  have key (σ : G) : ∃ s ∉ ξ, σ ≠ 1 → algebraMap C (integralClosure C E) s ∈
      Ideal.span (Set.range fun x : integralClosure C E ↦ σ • x - x) := by
    by_cases hσ : σ = 1
    · exact ⟨1, (Ideal.ne_top_iff_one ξ).mp (Ideal.IsPrime.ne_top ‹_›), fun h ↦ (h hσ).elim⟩
    · obtain ⟨s, hs, h⟩ := exists_mem_span_smul_sub (K := K) hCE ξ hval hint hG σ (hfree σ hσ)
      exact ⟨s, hs, fun _ ↦ h⟩
  choose s hs h using key
  have : Fintype G := Fintype.ofFinite G
  refine ⟨∏ σ, s σ, fun hm ↦ ?_, fun σ hσ ↦ ?_⟩
  · obtain ⟨σ, -, hσ⟩ := (Ideal.IsPrime.prod_mem_iff (p := ξ)).mp hm
    exact hs σ hσ
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ σ), map_mul]
    exact Ideal.mul_mem_right _ _ (h σ hσ)

end

/-- Freeness on the integral closure passes to a localization. -/
theorem span_eq_top_of_map {C C' E E' G : Type*} [CommRing C] [CommRing C'] [CommRing E]
    [CommRing E'] [Algebra C E] [Algebra C' E'] [Group G] [MulSemiringAction G E]
    [MulSemiringAction G E'] [SMulCommClass G C E] [SMulCommClass G C' E'] (φ : C →+* C')
    (ψ : E →+* E') (hφψ : ∀ c, ψ (algebraMap C E c) = algebraMap C' E' (φ c))
    (hψ : ∀ (g : G) (x : E), ψ (g • x) = g • ψ x) {s : C} (hs : IsUnit (φ s)) {σ : G}
    (h : algebraMap C (integralClosure C E) s ∈
      Ideal.span (Set.range fun x : integralClosure C E ↦ σ • x - x)) :
    Ideal.span (Set.range fun x : integralClosure C' E' ↦ σ • x - x) = ⊤ := by
  have hint (x : integralClosure C E) : IsIntegral C' (ψ x) :=
    x.2.map_of_comp_eq φ ψ (RingHom.ext fun c ↦ (hφψ c).symm)
  let ψ' : integralClosure C E →+* integralClosure C' E' :=
    (ψ.comp (integralClosure C E).val.toRingHom).codRestrict (integralClosure C' E') hint
  refine Ideal.eq_top_of_isUnit_mem _ (x := ψ' (algebraMap C _ s)) ?_ ?_
  · refine (Ideal.map_le_iff_le_comap (f := ψ')).mpr ?_ (Ideal.mem_map_of_mem ψ' h)
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨x, rfl⟩
    refine Ideal.subset_span ⟨ψ' x, ?_⟩
    have : ψ' (σ • x) = σ • ψ' x := Subtype.ext (hψ σ x)
    rw [map_sub, this]
  · have : ψ' (algebraMap C _ s) = algebraMap C' _ (φ s) := Subtype.ext (hφψ s)
    rw [this]
    exact hs.map _

end SectionConjecture.Standard.CoverSpecialization
