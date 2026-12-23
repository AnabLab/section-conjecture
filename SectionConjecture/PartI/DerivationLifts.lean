import SectionConjecture.PartI.FreeCover

/-!
# Derivations on an étale normalization

In the descent argument for Corollary 9.4 (`cor:full`), a derivation on the
covering field preserves its étale model if it preserves the base ring.
Reduce modulo the model and use the vanishing of relative differentials.
The quotient rule then gives stability of the local rings.
-/

namespace SectionConjecture

/-- **Leibniz maps over a formally unramified algebra.** If `S/A` is formally unramified,
an additive map from `S` to an `S`-module that satisfies the Leibniz rule and vanishes on
`A` is zero, since `Ω[S⁄A] = 0`. Used for the étale charts in Corollary 9.4 (`cor:full`). -/
theorem leibniz_eq_zero_of_formallyUnramified {A S M : Type*} [CommRing A] [CommRing S]
    [Algebra A S] [Algebra.FormallyUnramified A S] [AddCommGroup M] [Module S M]
    (d : S → M) (hadd : ∀ a b, d (a + b) = d a + d b)
    (hmul : ∀ a b, d (a * b) = a • d b + b • d a)
    (hA : ∀ a : A, d (algebraMap A S a) = 0) (s : S) : d s = 0 := by
  let : Module A M := Module.compHom M (algebraMap A S)
  have : IsScalarTower A S M := IsScalarTower.of_compHom A S M
  have hsmul (a : A) (x : S) : d (a • x) = a • d x := by
    rw [Algebra.smul_def, hmul, hA, smul_zero, add_zero, algebraMap_smul]
  let l : S →ₗ[A] M :=
    { toFun := d
      map_add' := hadd
      map_smul' := fun a x ↦ hsmul a x }
  let δ : Derivation A S M := Derivation.mk' l fun a b ↦ hmul a b
  have : Subsingleton (KaehlerDifferential A S) := inferInstance
  change δ s = 0
  rw [← Derivation.liftKaehlerDifferential_comp_D δ s,
    Subsingleton.elim (KaehlerDifferential.D A S s) 0, map_zero]

/-- **Stability under a derivation.** If `S/A` is formally unramified and
a derivation `D` of `N` sends `A` into `S`, then it sends `S` into `S`. Used for the étale
charts in Corollary 9.4 (`cor:full`). -/
theorem derivation_mem_range_of_formallyUnramified {R A S N : Type*} [CommRing R]
    [CommRing A] [CommRing S] [CommRing N] [Algebra A S] [Algebra S N] [Algebra A N]
    [IsScalarTower A S N] [Algebra.FormallyUnramified A S] [Algebra R N]
    (D : Derivation R N N)
    (hD : ∀ a : A, D (algebraMap A N a) ∈ Set.range (algebraMap S N)) (s : S) :
    D (algebraMap S N s) ∈ Set.range (algebraMap S N) := by
  let P : Submodule S N := LinearMap.range (Algebra.linearMap S N)
  have hadd (a b : S) : P.mkQ (D (algebraMap S N (a + b))) =
      P.mkQ (D (algebraMap S N a)) + P.mkQ (D (algebraMap S N b)) := by
    rw [map_add, map_add, map_add]
  have hleib (a b : S) : D (algebraMap S N (a * b)) =
      a • D (algebraMap S N b) + b • D (algebraMap S N a) := by
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← Algebra.smul_def,
      ← Algebra.smul_def]
  have hmul (a b : S) : P.mkQ (D (algebraMap S N (a * b))) =
      a • P.mkQ (D (algebraMap S N b)) + b • P.mkQ (D (algebraMap S N a)) := by
    rw [hleib, map_add, map_smul, map_smul]
  have hbase (a : A) : P.mkQ (D (algebraMap S N (algebraMap A S a))) = 0 := by
    obtain ⟨y, hy⟩ := hD a
    rw [← IsScalarTower.algebraMap_apply A S N, ← hy, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range.mpr ⟨y, rfl⟩
  have h : P.mkQ (D (algebraMap S N s)) = 0 :=
    leibniz_eq_zero_of_formallyUnramified (A := A)
      (fun x : S ↦ P.mkQ (D (algebraMap S N x))) hadd hmul hbase s
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp h
  exact ⟨y, hy⟩

/-- **Derivations extend to the places of a Dedekind model.** If a derivation of `N`
preserves a Dedekind domain `S` with fraction field `N`, it preserves every valuation
subring containing `S`, by the quotient rule in the localization. Used in Corollary 9.4
(`cor:full`). -/
theorem derivation_mem_valuationSubring_of_dedekind {R S N : Type*} [CommRing R]
    [CommRing S] [IsDedekindDomain S] [Field N] [Algebra S N] [IsFractionRing S N]
    [Algebra R N] (D : Derivation R N N)
    (hD : ∀ s : S, D (algebraMap S N s) ∈ Set.range (algebraMap S N))
    (V : ValuationSubring N) (hSV : ∀ s : S, algebraMap S N s ∈ V) {x : N} (hx : x ∈ V) :
    D x ∈ V := by
  by_cases hV : V = ⊤
  · rw [hV]
    exact ValuationSubring.mem_top _
  have hx' := hx
  rw [← WeilCurves.FunctionField.valuationSubringAtPrime_heightOneBelow V hV hSV] at hx'
  obtain ⟨a, s, hs, hxas⟩ := hx'
  have hsV : algebraMap S N s ∉ V.nonunits := by
    rw [← WeilCurves.FunctionField.mem_primeBelow (hR := hSV)]
    exact hs
  rw [ValuationSubring.mem_nonunits_iff_or, not_or, not_not] at hsV
  have hxas' : x = algebraMap S N a * (algebraMap S N s)⁻¹ := hxas
  have hxs : x * algebraMap S N s = algebraMap S N a := by
    rw [hxas', mul_assoc, inv_mul_cancel₀ hsV.1, mul_one]
  obtain ⟨a', ha'⟩ := hD a
  obtain ⟨s', hs'⟩ := hD s
  have hDx : D x =
      (algebraMap S N s)⁻¹ * (algebraMap S N a' - x * algebraMap S N s') := by
    rw [ha', hs', ← hxs, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left,
      inv_mul_cancel_left₀ hsV.1]
  rw [hDx]
  exact V.mul_mem _ _ hsV.2 (V.toSubring.sub_mem (hSV a') (V.mul_mem _ _ hx (hSV s')))
end SectionConjecture
