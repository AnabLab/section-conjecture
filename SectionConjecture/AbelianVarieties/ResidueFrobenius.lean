import SectionConjecture.AbelianVarieties.FrobeniusTorsion
import SectionConjecture.AbelianVarieties.GoodReductionGalois
import SectionConjecture.Standard.ConnectedEtale
import SectionConjecture.Standard.FixedResiduePoints
import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius on the reductions of points

Draft §2, `intnorms.tex` l.433–441. Let `𝒜` be a good model over `O`, `W` a valuation subring of
an algebraically closed field `Ω` over `O`, and `τ` an automorphism of `Ω/k` preserving `W` that
induces `y ↦ y^q` on the residue field `κ` of `W`, with `q > 1`. Then the points `x ∈ A(Ω)` fixed
by `τ^f` have reductions whose `p`-parts have bounded exponent, as long as `v_p(f)` is bounded
(`GoodModel.exists_pow_mul_nsmul_reduction_eq_zero_of_frobenius`).

Reduction commutes with `τ` (`GoodModel.reduction_map`), so these reductions are fixed by the
`f`-th power of the map `φ` that `τ` induces on `𝒜(κ)`. The fixed points of `φ^n` are the points
over the finite field `{y : y^{q^n} = y}` (`Standard.finite_fixed_pointMap`), `𝒜(κ)[p]` is finite
(`Standard.card_tateModuleLevel_special`), and `AV.exists_pow_mul_nsmul_eq_zero_of_iterate_eq`
does the rest.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace SectionConjecture

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}

theorem pointMap_congr {S S' : Type} [CommRing S] [CommRing S'] {f : O →+* S} {f' : O →+* S'}
    {g g' : S →+* S'} (hg : g = g') (h : g.comp f = f') (h' : g'.comp f = f') (x : 𝒜.PointOf f) :
    𝒜.pointMap g h x = 𝒜.pointMap g' h' x := by
  subst hg
  rfl

variable (hW : W.comap (algebraMap k Ω) = O)

theorem pow_comp_residueMap (σ : IsLocalRing.ResidueField W →+* IsLocalRing.ResidueField W)
    (hσ : σ.comp (residueMap hW) = residueMap hW) (n : ℕ) :
    (σ ^ n).comp (residueMap hW) = residueMap hW := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', RingHom.mul_def, RingHom.comp_assoc, ih, hσ]

theorem iterate_pointMap (σ : IsLocalRing.ResidueField W →+* IsLocalRing.ResidueField W)
    (hσ : σ.comp (residueMap hW) = residueMap hW) (n : ℕ) (x : 𝒜.PointOf (residueMap hW)) :
    (𝒜.pointMap σ hσ)^[n] x = 𝒜.pointMap (σ ^ n) (pow_comp_residueMap hW σ hσ n) x := by
  induction n with
  | zero => exact (pointMap_id 𝒜 _ x).symm
  | succ n ih =>
    rw [iterate_succ_apply', ih, pointMap_pointMap]
    exact pointMap_congr 𝒜 (pow_succ' σ n).symm _ _ x

theorem pow_mem_iff (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) (n : ℕ) (x : Ω) :
    (τ ^ n) x ∈ W ↔ x ∈ W := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, hτ, ih]

theorem residue_pow_apply (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) {q : ℕ}
    (hfrob : ∀ y, residueAut τ hτ y = y ^ q) (n : ℕ) (x : W) :
    IsLocalRing.residue W ⟨(τ ^ n) x, (pow_mem_iff τ hτ n x).2 x.2⟩ =
      IsLocalRing.residue W x ^ (q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hfrob (IsLocalRing.residue W ⟨(τ ^ n) x, (pow_mem_iff τ hτ n x).2 x.2⟩)
    rw [IsLocalRing.ResidueField.map_residue, ih, ← pow_mul, ← pow_succ] at h
    rw [← h]
    congr 1
    exact Subtype.ext (show (τ ^ (n + 1)) (x : Ω) = τ ((τ ^ n) x) by rw [pow_succ']; rfl)

theorem residueAut_pow (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) {q : ℕ}
    (hfrob : ∀ y, residueAut τ hτ y = y ^ q) (n : ℕ) (y : IsLocalRing.ResidueField W) :
    residueAut (τ ^ n) (pow_mem_iff τ hτ n) y = y ^ (q ^ n) := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  rw [IsLocalRing.ResidueField.map_residue, ← residue_pow_apply τ hτ hfrob n x]
  rfl

theorem residueAut_pow_eq_pow (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) {q : ℕ}
    (hfrob : ∀ y, residueAut τ hτ y = y ^ q) (n : ℕ) :
    residueAut (τ ^ n) (pow_mem_iff τ hτ n) = residueAut τ hτ ^ n := by
  ext y
  rw [residueAut_pow τ hτ hfrob n y]
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (residueAut τ hτ) n, RingHom.mul_def, RingHom.comp_apply, ← ih, hfrob,
      ← pow_mul, ← pow_succ]

theorem residueAut_symm_comp (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ x, τ x ∈ W ↔ x ∈ W)
    (hτ' : ∀ x, τ.symm x ∈ W ↔ x ∈ W) :
    (residueAut τ.symm hτ').comp (residueAut τ hτ) = RingHom.id _ := by
  ext y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  rw [RingHom.comp_apply, IsLocalRing.ResidueField.map_residue,
    IsLocalRing.ResidueField.map_residue, RingHom.id_apply]
  exact congrArg _ (Subtype.ext (τ.symm_apply_apply (x : Ω)))

/-- The map induced on `𝒜(κ)` by an automorphism of `Ω/k` preserving `W` is injective. -/
theorem injective_pointMap_residueAut (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) :
    Injective (𝒜.pointMap (residueAut τ hτ) (residueAut_comp_residueMap hW τ hτ)) := by
  have hτ' : ∀ x, τ.symm x ∈ W ↔ x ∈ W := fun x => by
    rw [← hτ, AlgEquiv.apply_symm_apply]
  refine LeftInverse.injective (g := 𝒜.pointMap (residueAut τ.symm hτ')
    (residueAut_comp_residueMap hW τ.symm hτ')) fun x => ?_
  rw [pointMap_pointMap, pointMap_congr 𝒜 (residueAut_symm_comp τ hτ hτ') _ (by rfl),
    pointMap_id]

/-- If `σ` acts on `κ` as `y ↦ y^N` with `N > 1`, it has finitely many fixed points on `𝒜(κ)`. -/
theorem finite_fixed_pointMap_of_pow (σ : IsLocalRing.ResidueField W →+* IsLocalRing.ResidueField W)
    (hσ : σ.comp (residueMap hW) = residueMap hW) {N : ℕ} (hN : 1 < N) (hσN : ∀ y, σ y = y ^ N) :
    Finite {x // 𝒜.pointMap σ hσ x = x} := by
  have hne : (Polynomial.X ^ N - Polynomial.X : Polynomial (IsLocalRing.ResidueField W)) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ hN
  have hroots : Finite {y // σ y = y} := by
    refine Set.Finite.to_subtype ((Polynomial.finite_setOfPred_isRoot hne).subset ?_)
    intro y hy
    have hy' : y ^ N = y := (hσN y).symm.trans hy
    show Polynomial.IsRoot _ y
    simp [hy']
  exact Standard.finite_fixed_pointMap 𝒜 hW σ hσ hroots

/-- `𝒜(κ)[p]` is finite when `Ω` is algebraically closed. -/
theorem finite_nsmul_eq_zero_special [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] :
    Finite {x : 𝒜.PointOf (residueMap hW) // p • x = 0} := by
  have hc := Standard.card_tateModuleLevel_special 𝒜 hW p 1
  have : Finite (TauCeti.TateModuleLevel p (𝒜.PointOf (residueMap hW)) 1) :=
    Nat.finite_of_card_ne_zero (by
      rw [hc]; exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  let e : TauCeti.TateModuleLevel p (𝒜.PointOf (residueMap hW)) 1 ≃
      {x : 𝒜.PointOf (residueMap hW) // p • x = 0} :=
    Equiv.subtypeEquivRight fun x => by
      rw [AddSubgroup.torsionBy.nsmul_iff, pow_one]
  exact Finite.of_equiv _ e

/-- **The `p`-parts of the reductions of Frobenius-fixed points have bounded exponent** (draft §2
l.433–441). Let `τ` be an automorphism of `Ω/k` preserving `W` and inducing `y ↦ y^q` on the
residue field, with `q > 1`. There is `E` such that for every `f > 0` with `v_p(f) ≤ H'` and every
`x ∈ A(Ω)` fixed by `τ^f`, the reduction of `x` is killed by `p^E m` for some `m` prime to `p`. -/
theorem _root_.SAV.AbVar.GoodModel.exists_pow_mul_nsmul_reduction_eq_zero_of_frobenius
    [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] (τ : Ω ≃ₐ[k] Ω) (hτ : ∀ x, τ x ∈ W ↔ x ∈ W) {q : ℕ}
    (hq : 1 < q) (hfrob : ∀ y, residueAut τ hτ y = y ^ q) (H' : ℕ) :
    ∃ E : ℕ, ∀ f : ℕ, 0 < f → padicValNat p f ≤ H' → ∀ x : A.Point Ω,
      A.map ((τ ^ f : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω) x = x →
        ∃ m : ℕ, 0 < m ∧ m.Coprime p ∧ (p ^ E * m) • 𝒜.reduction hW x = 0 := by
  have hψ := residueAut_comp_residueMap hW τ hτ
  have hit (n : ℕ) (y : 𝒜.PointOf (residueMap hW)) :
      (𝒜.pointMap (residueAut τ hτ) hψ)^[n] y = 𝒜.pointMap (residueAut (τ ^ n)
        (pow_mem_iff τ hτ n)) (residueAut_comp_residueMap hW (τ ^ n) (pow_mem_iff τ hτ n)) y := by
    rw [iterate_pointMap]
    exact pointMap_congr 𝒜 (residueAut_pow_eq_pow τ hτ hfrob n).symm _ _ y
  have hfin (n : ℕ) (hn : 0 < n) :
      Finite {y // (𝒜.pointMap (residueAut τ hτ) hψ)^[n] y = y} := by
    have := finite_fixed_pointMap_of_pow 𝒜 hW _
      (residueAut_comp_residueMap hW (τ ^ n) (pow_mem_iff τ hτ n)) (Nat.one_lt_pow hn.ne' hq)
      (residueAut_pow τ hτ hfrob n)
    exact Finite.of_equiv _ (Equiv.subtypeEquivRight fun y => by rw [hit])
  obtain ⟨E, hE⟩ := AV.exists_pow_mul_nsmul_eq_zero_of_iterate_eq _ p
    (injective_pointMap_residueAut 𝒜 hW τ hτ) (finite_nsmul_eq_zero_special 𝒜 hW p) hfin H'
  refine ⟨E, fun f hf hfp x hx => hE f hf hfp _ ?_⟩
  have h := 𝒜.reduction_map hW (τ ^ f) (pow_mem_iff τ hτ f) x
  rw [hx] at h
  rw [hit, ← h]

end SectionConjecture
