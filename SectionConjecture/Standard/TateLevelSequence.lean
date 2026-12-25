import SectionConjecture.Standard.LocalTateH1Finite
import SectionConjecture.Standard.PadicQuotientCard
import SectionConjecture.Standard.SectionLongExact

/-!
# The sequence `0 → T_pA → T_pA → A[p^n] → 0` in continuous cohomology

Multiplication by `p^n` on the Tate module `T_pA`, followed by the projection to `A[p^n]`, is a
short exact sequence of topological `G_L`-modules, and it has a continuous section because
`A[p^n]` is discrete. So it gives the long exact sequence
`Hⁱ(G_L, T_pA) → Hⁱ(G_L, T_pA) → Hⁱ(G_L, A[p^n]) → Hⁱ⁺¹(G_L, T_pA)`
(`Standard/SectionLongExact.lean`; J. Tate, *Relations between K₂ and Galois cohomology*,
Invent. Math. 36 (1976), §2):
* the kernel of `Hⁱ(T_pA) → Hⁱ(A[p^n])` is `p^n Hⁱ(T_pA)`
  (`exists_pow_nsmul_eq_of_coeffMap_proj_eq_zero`, `coeffMap_proj_pow_nsmul`);
* its cokernel embeds in `Hⁱ⁺¹(G_L, T_pA)` (`exists_connecting_proj`).

Over a nonarchimedean local field, classes of `H²(G_L, T_pA)` are detected at the finite levels
(`eq_zero_of_forall_proj_eq_zero`), so `H²(G_L, T_pA)` is finite when the `H²(G_L, A[p^n])` are
finite of bounded order (`finite_tateZ_H2_of_forall_card_le`).
-/

open TauCeti SAV CategoryTheory Topology

namespace SectionConjecture.Standard.TateLevels

noncomputable section

variable {k : Type} [Field k] (A : AbVar k) (L : Type) [Field L] [Algebra k L]
  (p : ℕ) [Fact p.Prime]

local notation "G" => Field.absoluteGaloisGroup L

/-- Multiplication by `p^n` on `T_pA` followed by the projection to `A[p^n]` vanishes. -/
private theorem pow_smul_comp_proj (n : ℕ) :
    (((p ^ n : ℕ) : ℤ) • 𝟙 (tateZ A L p)) ≫ proj A L p n = 0 := by
  ext x
  have hf : ((((p ^ n : ℕ) : ℤ) • 𝟙 (tateZ A L p)) : tateZ A L p ⟶ tateZ A L p).hom x =
      p ^ n • x := by
    change ((p ^ n : ℕ) : ℤ) • x = p ^ n • x
    exact natCast_zsmul _ _
  exact (congrArg (LocalTate.levelProjHom A L p n) hf).trans
    (LocalTate.levelProjHom_pow_nsmul n x)

/-- The sequence `T_pA → T_pA → A[p^n]` of multiplication by `p^n` and projection. -/
private abbrev powProj (n : ℕ) : ShortComplex (TopRep ℤ G) :=
  ShortComplex.mk (((p ^ n : ℕ) : ℤ) • 𝟙 (tateZ A L p)) (proj A L p n)
    (pow_smul_comp_proj A L p n)

private theorem powProj_f_apply (n : ℕ) (x : tateZ A L p) :
    (powProj A L p n).f.hom x = p ^ n • x := by
  change ((p ^ n : ℕ) : ℤ) • x = p ^ n • x
  exact natCast_zsmul _ _

private theorem powProj_f_injective (n : ℕ) : Function.Injective (powProj A L p n).f.hom := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [powProj_f_apply] at hx
  let y : TateMod A L p := x
  have hy : p ^ n • y = 0 := hx
  change y = 0
  refine TateModule.ext fun i ↦ Subtype.ext ?_
  rw [TateModule.coe_proj_eq_pow_nsmul y i n, map_zero]
  have h := congrArg (fun z : TateMod A L p ↦ ((TateModule.proj (i + n) z :
    TateModuleLevel p _ _) : A.Point (AlgebraicClosure L))) hy
  simpa only [map_nsmul, map_zero, AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using h

private theorem powProj_isEmbedding [CharZero k] (n : ℕ) :
    IsEmbedding (powProj A L p n).f.hom := by
  obtain ⟨r, hr⟩ := AV.tate_card A (AlgebraicClosure L) p
  have : ∀ i, Finite (TateModuleLevel p (A.Point (AlgebraicClosure L)) i) := fun i ↦
    Nat.finite_of_card_ne_zero (by
      rw [hr i]
      exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have : CompactSpace (tateZ A L p) :=
    inferInstanceAs (CompactSpace (TateModule p (A.Point (AlgebraicClosure L))))
  have : T2Space (tateZ A L p) :=
    inferInstanceAs (T2Space (TateModule p (A.Point (AlgebraicClosure L))))
  exact ((powProj A L p n).f.hom.continuous.isClosedEmbedding
    (powProj_f_injective A L p n)).isEmbedding

private theorem powProj_exact (n : ℕ) :
    Function.Exact (powProj A L p n).f.hom (powProj A L p n).g.hom := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := LocalTate.exists_pow_nsmul_eq_of_proj_eq_zero (k := n)
      (x := (x : TateMod A L p)) hx
    exact ⟨y, (powProj_f_apply A L p n y).trans hy⟩
  · rintro ⟨y, rfl⟩
    rw [powProj_f_apply]
    exact LocalTate.levelProjHom_pow_nsmul n y

private theorem exists_section_powProj [CharZero k] (n : ℕ) :
    ∃ σ : C(G × (powProj A L p n).X₃.V, (powProj A L p n).X₂.V),
      (∀ h z, (powProj A L p n).g.hom (σ (h, z)) = z) ∧
      ∀ g h z, (powProj A L p n).X₂.ρ g (σ (h, z)) = σ (g * h, (powProj A L p n).X₃.ρ g z) := by
  have : DiscreteTopology (levelZ A L p n) := inferInstanceAs (DiscreteTopology (Level A L p n))
  have hsurj : Function.Surjective (proj A L p n).hom :=
    TateModule.proj_surjective (fun m ↦ TateModule.tateModuleTransition_surjective_of_natCard
      (Fact.out : p.Prime).ne_zero (card_tateModuleLevel_eq A (AlgebraicClosure L) p) m) n
  let ρY : C(G × levelZ A L p n, levelZ A L p n) :=
    ⟨fun q ↦ (levelZ A L p n).ρ q.1 q.2, continuous_levelZ_action A L p n⟩
  let ρT : C(G × tateZ A L p, tateZ A L p) :=
    ⟨fun q ↦ (tateZ A L p).ρ q.1 q.2, continuous_tateRep A L p⟩
  let inv : C(G × levelZ A L p n, G × levelZ A L p n) :=
    ⟨fun q ↦ (q.1⁻¹, q.2), continuous_fst.inv.prodMk continuous_snd⟩
  let s : C(levelZ A L p n, tateZ A L p) :=
    ⟨Function.surjInv hsurj, continuous_of_discreteTopology⟩
  let σ : C(G × levelZ A L p n, tateZ A L p) :=
    ρT.comp (ContinuousMap.fst.prodMk (s.comp (ρY.comp inv)))
  have hσ (h : G) (z : levelZ A L p n) :
      σ (h, z) = (tateZ A L p).ρ h (Function.surjInv hsurj ((levelZ A L p n).ρ h⁻¹ z)) := rfl
  refine ⟨σ, fun h z ↦ ?_, fun g h z ↦ ?_⟩
  · change (proj A L p n).hom (σ (h, z)) = z
    rw [hσ, TopRep.hom_comm_apply, Function.surjInv_eq hsurj, ← mul_apply_eq_comp,
      ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  · change (tateZ A L p).ρ g (σ (h, z)) = σ (g * h, (levelZ A L p n).ρ g z)
    rw [hσ, hσ, ← mul_apply_eq_comp ((levelZ A L p n).ρ (g * h)⁻¹), ← map_mul,
      mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, map_mul, mul_apply_eq_comp]

/-- **Exactness at `Hⁱ(G_L, T_pA)`.** A class of `Hⁱ(G_L, T_pA)` that vanishes in
`Hⁱ(G_L, A[p^n])` is divisible by `p^n`: the sequence `0 → T_pA → T_pA → A[p^n] → 0` has a
continuous section, so it gives a long exact sequence
(`exists_coeffMap_eq_of_coeffMap_eq_zero_of_section`). -/
theorem exists_pow_nsmul_eq_of_coeffMap_proj_eq_zero [CharZero k] (n i : ℕ)
    (x : continuousCohomology i (tateZ A L p))
    (hx : ContinuousCohomology.coeffMap (proj A L p n) i x = 0) : ∃ y, p ^ n • y = x := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_section_powProj A L p n
  obtain ⟨y, hy⟩ := exists_coeffMap_eq_of_coeffMap_eq_zero_of_section (powProj A L p n)
    (powProj_isEmbedding A L p n) (powProj_exact A L p n) σ hσ hσ' x hx
  refine ⟨y, ?_⟩
  rw [← hy]
  change p ^ n • y = ContinuousCohomology.coeffMap (((p ^ n : ℕ) : ℤ) • 𝟙 (tateZ A L p)) i y
  rw [LocalTate.coeffMap_smul_id_apply, natCast_zsmul]

/-- The image of `p^n Hⁱ(G_L, T_pA)` in `Hⁱ(G_L, A[p^n])` vanishes. -/
theorem coeffMap_proj_pow_nsmul (n i : ℕ) (y : continuousCohomology i (tateZ A L p)) :
    ContinuousCohomology.coeffMap (proj A L p n) i (p ^ n • y) = 0 := by
  have h0 : ContinuousCohomology.coeffMap (0 : tateZ A L p ⟶ levelZ A L p n) i = 0 :=
    (ContinuousCohomology.continuousCohomologyFunctor ℤ G i).map_zero _ _
  rw [← natCast_zsmul, ← LocalTate.coeffMap_smul_id_apply, LocalTate.coeffMap_coeffMap_apply,
    pow_smul_comp_proj, h0]
  rfl

/-- **Exactness at `Hⁱ(G_L, A[p^n])`.** There is a connecting map
`Hⁱ(G_L, A[p^n]) → Hⁱ⁺¹(G_L, T_pA)` whose kernel consists of images of classes of
`Hⁱ(G_L, T_pA)` (`exists_connecting_of_section`). -/
theorem exists_connecting_proj [CharZero k] (n i : ℕ) :
    ∃ δ : continuousCohomology i (levelZ A L p n) →+ continuousCohomology (i + 1) (tateZ A L p),
      ∀ w, δ w = 0 → ∃ y, ContinuousCohomology.coeffMap (proj A L p n) i y = w := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_section_powProj A L p n
  exact exists_connecting_of_section (powProj A L p n) (powProj_isEmbedding A L p n)
    (powProj_exact A L p n) σ hσ hσ' i

/-- A class of `Hⁱ(G_L, T_pA)` that vanishes at level `N` vanishes at every lower level. -/
theorem coeffMap_proj_eq_zero_of_le_of_eq_zero (i : ℕ) {n N : ℕ} (h : n ≤ N)
    (x : continuousCohomology i (tateZ A L p))
    (hx : ContinuousCohomology.coeffMap (proj A L p N) i x = 0) :
    ContinuousCohomology.coeffMap (proj A L p n) i x = 0 := by
  induction N, h using Nat.le_induction with
  | base => exact hx
  | succ N _ ih =>
    refine ih ?_
    rw [← proj_step, ← LocalTate.coeffMap_coeffMap_apply, hx, map_zero]

/-- If the groups `H²(G_L, A[p^n])` are finite of order at most `B`, then so is `H²(G_L, T_pA)`:
finitely many distinct classes are separated at one finite level
(`eq_zero_of_forall_proj_eq_zero`, `coeffMap_proj_eq_zero_of_le_of_eq_zero`). -/
theorem finite_tateZ_H2_of_forall_card_le [CharZero k] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L]
    (hfin : ∀ n, Finite (continuousCohomology 2 (levelZ A L p n)))
    (B : ℕ) (hB : ∀ n, Nat.card (continuousCohomology 2 (levelZ A L p n)) ≤ B) :
    Finite (continuousCohomology 2 (tateZ A L p)) ∧
      Nat.card (continuousCohomology 2 (tateZ A L p)) ≤ B := by
  classical
  let H := continuousCohomology 2 (tateZ A L p)
  let c (n : ℕ) : H → continuousCohomology 2 (levelZ A L p n) :=
    ContinuousCohomology.coeffMap (proj A L p n) 2
  have hsep (x y : H) (hxy : x ≠ y) : ∃ n, c n (x - y) ≠ 0 := by
    by_contra h
    push Not at h
    exact hxy (sub_eq_zero.mp (eq_zero_of_forall_proj_eq_zero A L p _ h))
  have hs (s : Finset H) : s.card ≤ B := by
    let f (q : H × H) : ℕ := if h : q.1 ≠ q.2 then (hsep q.1 q.2 h).choose else 0
    let N := (s ×ˢ s).sup f
    have := hfin N
    have hinj : Function.Injective fun x : s ↦ c N x := by
      intro x y hxy
      by_contra hne
      have hne' : (x : H) ≠ y := fun h ↦ hne (Subtype.ext h)
      have hle : f (x, y) ≤ N := Finset.le_sup (Finset.mem_product.mpr ⟨x.2, y.2⟩)
      have hf : f (x, y) = (hsep x y hne').choose := by simp [f, hne']
      refine (hsep x y hne').choose_spec
        (coeffMap_proj_eq_zero_of_le_of_eq_zero A L p 2 (hf ▸ hle) _ ?_)
      rw [map_sub, sub_eq_zero]
      exact hxy
    have := Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at this
    exact this.trans (hB N)
  have hfinH : Finite H := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs'⟩ := Infinite.exists_subset_card_eq H (B + 1)
    have := hs s
    omega
  refine ⟨hfinH, ?_⟩
  have := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact hs Finset.univ

end

end SectionConjecture.Standard.TateLevels
