import SectionConjecture.Phase2.MinimalProducts.Fixed

/-!
# Fields of definition of the components of a hypersurface section

Galois descent for the component chosen in the proof of `prop:minimal-products` (1) in §5 of
*The Abelian Zilber–Pink Conjecture* (24 September 2026, `05-minimal.tex`, lines 167–171). If `p`
and `P` are defined over a number field `F`, the automorphisms of `k` over `F` permute the
components of the section of `p` by `P`. There are at most `numComp` of them, so the stabilizer of a
component has index at most `numComp`, and its fixed field is a field of definition of degree at
most `numComp` over `F` (`exists_field_component`).
-/

open MvPolynomial

namespace SectionConjecture.Phase2.MinimalProducts

variable {k σ : Type} [Field k] [Fintype σ]

/-- The action of an automorphism of `k` on ideals of polynomials, by its action on the
coefficients. -/
noncomputable def gact {F : Type} [Field F] [Algebra F k] (τ : k ≃ₐ[F] k)
    (I : Ideal (MvPolynomial σ k)) : Ideal (MvPolynomial σ k) :=
  I.comap (map ((τ⁻¹ : k ≃ₐ[F] k) : k →+* k))

omit [Fintype σ] in
theorem map_mul_aut {F : Type} [Field F] [Algebra F k] (τ τ' : k ≃ₐ[F] k)
    (P : MvPolynomial σ k) :
    map ((τ * τ' : k ≃ₐ[F] k) : k →+* k) P = map (τ : k →+* k) (map (τ' : k →+* k) P) := by
  rw [map_map]
  rfl

omit [Fintype σ] in
theorem map_one_aut {F : Type} [Field F] [Algebra F k] (P : MvPolynomial σ k) :
    map ((1 : k ≃ₐ[F] k) : k →+* k) P = P :=
  map_id P

/-- The action on ideals as a `MulAction`. -/
@[instance_reducible] noncomputable def gactMulAction (F : Type) [Field F] [Algebra F k] :
    MulAction (k ≃ₐ[F] k) (Ideal (MvPolynomial σ k)) where
  smul := gact
  one_smul I := by
    ext P
    change map _ P ∈ I ↔ P ∈ I
    rw [inv_one, map_one_aut]
  mul_smul τ τ' I := by
    ext P
    change map _ P ∈ I ↔ map _ (map _ P) ∈ I
    rw [mul_inv_rev, map_mul_aut]

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- **Galois descent of a component** (`05-minimal.tex`, lines 167–171). -/
theorem exists_field_component {D e : ℕ} {F : IntermediateField ℚ k} [FiniteDimensional ℚ F]
    {p : Ideal (MvPolynomial σ k)} [hp : p.IsPrime] (hh : IsHom p) (hD : CutBy D p)
    (hs : IsStable F p) {P : MvPolynomial σ k} (hP : P.IsHomogeneous e) (hPp : P ∉ p)
    (hPF : ∃ Q : MvPolynomial σ F, map F.val.toRingHom Q = P) {q : Ideal (MvPolynomial σ k)}
    (hq : q ∈ (p ⊔ Ideal.span {P}).minimalPrimes) :
    ∃ F' : IntermediateField ℚ k, F ≤ F' ∧ FiniteDimensional ℚ F' ∧
      Module.finrank ℚ F' ≤ numComp (Fintype.card σ) D e * Module.finrank ℚ F ∧
        IsStable F' q := by
  classical
  have : Algebra.IsAlgebraic F k := Algebra.IsAlgebraic.tower_top (K := ℚ) _
  have : IsAlgClosure F k := ⟨inferInstance, inferInstance⟩
  have : IsGalois F k := {}
  let _ := gactMulAction (σ := σ) (k := k) F
  set J := p ⊔ Ideal.span {P}
  obtain ⟨Q, hQ⟩ := hPF
  -- the automorphisms preserve `J`
  have hJ (τ : k ≃ₐ[F] k) (R : MvPolynomial σ k) (hR : R ∈ J) : map (τ : k →+* k) R ∈ J := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hR
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
    have hPτ : map (τ : k →+* k) P = P := by
      have hc : (τ : k →+* k).comp F.val.toRingHom = F.val.toRingHom :=
        RingHom.ext fun x : F => τ.commutes x
      rw [← hQ, map_map, hc]
    rw [map_add, map_mul, hPτ]
    exact J.add_mem (Ideal.mem_sup_left (hs τ a ha))
      (J.mul_mem_left _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self P)))
  have hsmul (τ : k ≃ₐ[F] k) (I : Ideal (MvPolynomial σ k)) (R : MvPolynomial σ k) :
      R ∈ τ • I ↔ map ((τ⁻¹ : k ≃ₐ[F] k) : k →+* k) R ∈ I := Iff.rfl
  have hinv (τ : k ≃ₐ[F] k) (R : MvPolynomial σ k) :
      map (τ : k →+* k) (map ((τ⁻¹ : k ≃ₐ[F] k) : k →+* k) R) = R := by
    rw [← map_mul_aut, mul_inv_cancel, map_one_aut]
  have hinv' (τ : k ≃ₐ[F] k) (R : MvPolynomial σ k) :
      map ((τ⁻¹ : k ≃ₐ[F] k) : k →+* k) (map (τ : k →+* k) R) = R := by
    rw [← map_mul_aut, inv_mul_cancel, map_one_aut]
  -- the orbit of `q` consists of components
  have horb (τ : k ≃ₐ[F] k) : τ • q ∈ J.minimalPrimes := by
    have hq' : q.IsPrime := hq.1.1
    have hJq (R : MvPolynomial σ k) (hR : R ∈ J) : R ∈ τ • q := hq.1.2 (hJ _ R hR)
    refine ⟨⟨Ideal.comap_isPrime _ _, hJq⟩, fun r ⟨hr, hJr⟩ hrq => ?_⟩
    have h1 : q ≤ τ⁻¹ • r := by
      refine hq.2 ⟨Ideal.comap_isPrime _ _, fun R hR => ?_⟩ fun R hR => ?_
      · rw [hsmul, inv_inv]
        exact hJr (hJ _ R hR)
      · rw [hsmul, inv_inv] at hR
        have := hrq hR
        rw [hsmul, hinv'] at this
        exact this
    intro R hR
    have := h1 hR
    rw [hsmul, inv_inv, hinv] at this
    exact this
  -- the stabilizer has bounded index
  set S := MulAction.stabilizer (k ≃ₐ[F] k) q
  have hS : S.index ≤ numComp (Fintype.card σ) D e := by
    rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq]
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ k) J
    refine le_trans ?_ (ncard_minimalPrimes_le hh hD hP hPp)
    rw [← Nat.card_coe_set_eq]
    have := hfin.to_subtype
    exact Nat.card_mono hfin fun x (hx : x ∈ MulAction.orbit _ q) => by
      obtain ⟨τ, rfl⟩ := hx
      exact horb τ
  have hS0 : S.index ≠ 0 := by
    intro h0
    rw [MulAction.index_stabilizer] at h0
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial σ k) J
    have := (hfin.subset fun x (hx : x ∈ MulAction.orbit _ q) => by
      obtain ⟨τ, rfl⟩ := hx
      exact horb τ).to_subtype
    have : Nonempty (MulAction.orbit (k ≃ₐ[F] k) q) := ⟨⟨q, MulAction.mem_orbit_self q⟩⟩
    exact (Nat.card_pos (α := MulAction.orbit (k ≃ₐ[F] k) q)).ne' h0
  -- the stabilizer is open
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian q : q.FG)
  let A : Finset k := G.biUnion coeffs
  let M := IntermediateField.adjoin F (A : Set k)
  have hM : FiniteDimensional F M :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hMS : M.fixingSubgroup ≤ S := by
    have hfixq (τ : k ≃ₐ[F] k) (hτ : τ ∈ M.fixingSubgroup) (R : MvPolynomial σ k)
        (hR : R ∈ q) : map (τ : k →+* k) R ∈ q := by
      have hg (g : MvPolynomial σ k) (hg : g ∈ G) : map (τ : k →+* k) g = g := by
        ext m
        rw [coeff_map]
        by_cases h0 : coeff m g = 0
        · simp [h0]
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hτ _
          (IntermediateField.subset_adjoin F _ (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
            ⟨g, hg, mem_coeffs_iff.mpr ⟨m, mem_support_iff.mpr h0, rfl⟩⟩)))
      rw [← hG] at hR ⊢
      induction hR using Submodule.span_induction with
      | mem g hg' => rw [hg g hg']; exact Submodule.subset_span hg'
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul a b _ hb =>
        rw [smul_eq_mul, map_mul]
        exact Ideal.mul_mem_left _ _ hb
    intro τ hτ
    change τ • q = q
    ext R
    rw [hsmul]
    constructor
    · intro h
      have := hfixq τ hτ _ h
      rwa [hinv] at this
    · exact hfixq τ⁻¹ (M.fixingSubgroup.inv_mem hτ) R
  have hSo : IsOpen (S : Set (k ≃ₐ[F] k)) :=
    Subgroup.isOpen_mono hMS ((InfiniteGalois.isOpen_iff_finite M).mpr hM)
  let Sc : ClosedSubgroup (k ≃ₐ[F] k) := ⟨S, Subgroup.isClosed_of_isOpen S hSo⟩
  -- the fixed field
  set F'' := IntermediateField.fixedField Sc.toSubgroup
  have hfix : F''.fixingSubgroup = S := InfiniteGalois.fixingSubgroup_fixedField Sc
  have hrank : Module.finrank F F'' = S.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix]
  have hF'' : FiniteDimensional F F'' :=
    Module.finite_of_finrank_pos (by rw [hrank]; exact Nat.pos_of_ne_zero hS0)
  have : FiniteDimensional ℚ F'' := FiniteDimensional.trans ℚ F F''
  refine ⟨F''.restrictScalars ℚ, fun x hx => ?_, ?_, ?_, ?_⟩
  · rw [IntermediateField.mem_restrictScalars]
    intro ⟨τ, _⟩
    exact τ.commutes ⟨x, hx⟩
  · exact this
  · have h1 := Module.finrank_mul_finrank ℚ F F''
    change Module.finrank ℚ F'' ≤ _
    rw [← h1, hrank, mul_comm]
    exact Nat.mul_le_mul_right _ hS
  · intro τ' R hR
    let τ : k ≃ₐ[F] k := { τ'.toRingEquiv with commutes' := fun x => τ'.commutes ⟨x, by
      rw [IntermediateField.mem_restrictScalars]
      intro ⟨σ', _⟩
      exact σ'.commutes x⟩ }
    have hτ : τ ∈ S := by
      rw [← hfix]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => τ'.commutes ⟨x, hx⟩
    have h1 : τ⁻¹ • q = q := S.inv_mem hτ
    have h2 : R ∈ τ⁻¹ • q := h1.symm ▸ hR
    rw [hsmul, inv_inv] at h2
    exact h2

end SectionConjecture.Phase2.MinimalProducts
