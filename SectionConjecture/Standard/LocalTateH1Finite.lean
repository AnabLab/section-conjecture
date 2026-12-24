import SectionConjecture.Standard.TateDuality
import SectionConjecture.Standard.LocalGaloisCohomology
import SectionConjecture.Standard.LocalFieldPadic

/-!
# `H¹(G_F, T_pA)` is finite away from `p`

Let `F` be a nonarchimedean local field of characteristic zero whose residue characteristic is
not `p`, and `A` an abelian variety over a subfield `k`. Then `H¹(G_F, T_pA)` is finite (Milne,
*Arithmetic Duality Theorems*, 2nd ed., I.2.3 and I.2.8).

* **The orders at the finite levels are bounded** (`TateLevels.exists_card_H1_le`). Since
  `#A[p^n]` is prime to the residue characteristic, Tate's local Euler characteristic formula
  (`card_continuousCohomology_one_padic`) gives `#H¹(A[p^n]) = #H⁰(A[p^n]) · #H²(A[p^n])`. Here
  `H⁰(A[p^n]) = A(F)[p^n]`, and `H²(A[p^n])` is the character group of `A^∨(F)[p^n]` by local
  duality (`exists_dual_finite_tate_H2`). One integer kills the rational `p`-primary torsion of
  `A` and of `A^∨` (`exists_nsmul_eq_zero_local_torsion`), so these orders are bounded.
* **A class is determined at the finite levels** (`TateLevels.eq_zero_of_forall_proj_eq_zero_one`),
  since the `H⁰(G_F, A[p^n])` are finite, and a class that vanishes at level `N` vanishes at every
  lower level. So finitely many classes are separated at one level, which bounds their number
  (`TateLevels.finite_tateRep_H1_of_forall_card_le`).

The Euler characteristic formula is stated for finite extensions of `ℚ_ℓ`; a local field of
characteristic zero is one (`exists_padicAlgebra_of_isNonarchimedeanLocalField`).
-/

open TauCeti SAV CategoryTheory ContCohomology

namespace SectionConjecture.Standard

noncomputable section

open scoped ValuativeRel in
/-- **Standard result.** A nonarchimedean local field `F` of characteristic zero is a finite
extension of `ℚ_ℓ`, where `ℓ` is its residue characteristic: the closure of `ℚ` in `F` is the
completion of `ℚ` for the restriction of the valuation, which is the `ℓ`-adic one, and `F` is
finite over it because it is locally compact. J. Neukirch, *Algebraic Number Theory*, Springer,
1999, Chapter II, Proposition (5.2); J.-P. Serre, *Local Fields*, Springer, 1979, Chapter II,
§5. Searched Mathlib (`NumberTheory/LocalField`, `NumberTheory/Padics`) and TauCeti
(`NumberTheory/LocalField`): they have the converse (finite extensions of `ℚ_[p]` are
nonarchimedean local fields, `TauCeti.finiteExtension_isNonarchimedeanLocalField`) but not this
direction. -/
theorem exists_padicAlgebra_of_isNonarchimedeanLocalField (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime), ((ℓ : ℕ) : 𝓀[F]) = 0 ∧
      ∃ _ : Algebra ℚ_[ℓ] F, FiniteDimensional ℚ_[ℓ] F := by
  have : Fact (ringChar 𝓀[F]).Prime := ⟨CharP.char_is_prime 𝓀[F] _⟩
  have h0 : ((ringChar 𝓀[F] : ℕ) : 𝓀[F]) = 0 := ringChar.Nat.cast_ringChar
  obtain ⟨φ, hφ⟩ := exists_continuous_padicRingHom h0
  let : Algebra ℚ_[ringChar 𝓀[F]] F := φ.toAlgebra
  have : ContinuousSMul ℚ_[ringChar 𝓀[F]] F := continuousSMul_of_algebraMap _ _ hφ
  have : T2Space F := t2Space_of_isValuativeTopology F
  exact ⟨ringChar 𝓀[F], inferInstance, h0, inferInstance,
    FiniteDimensional.of_locallyCompactSpace ℚ_[ringChar 𝓀[F]]⟩

namespace TateLevels

section Limit

variable {k : Type} [Field k] (A : AbVar k) (L : Type) [Field L] [Algebra k L]
  (p : ℕ) [Fact p.Prime]

local notation "G" => Field.absoluteGaloisGroup L

omit [Fact p.Prime] in
theorem continuous_levelZ_action (n : ℕ) :
    Continuous fun q : G × levelZ A L p n ↦ (levelZ A L p n).ρ q.1 q.2 := by
  let : DiscreteTopology (levelZ A L p n) := inferInstanceAs (DiscreteTopology (Level A L p n))
  refine continuous_prod_of_discrete_right.2 fun x ↦ IsLocallyConstant.continuous ?_
  exact IsLocallyConstant.desc (fun σ : G ↦ ((levelZ A L p n).ρ σ x :
    TateModuleLevel p (A.Point (AlgebraicClosure L)) n)) Subtype.val
    (A.continuous_action (K := L) (x : TateModuleLevel p (A.Point (AlgebraicClosure L)) n).val)
    Subtype.val_injective

theorem isFiniteDiscreteRep_levelZ [CharZero k] (n : ℕ) : IsFiniteDiscreteRep (levelZ A L p n) :=
  ⟨inferInstance, inferInstanceAs (DiscreteTopology (Level A L p n)),
    continuous_levelZ_action A L p n⟩

/-- A class in continuous `H¹(G_L, T_pA)` vanishes if its projections to `A[p^n]` vanish for
all `n`: the kernel is `lim¹ H⁰(G_L, A[p^n])`, which vanishes since these groups are finite
(`eq_zero_of_map_eq_zero_of_isInverseLimit`). -/
theorem eq_zero_of_forall_proj_eq_zero_one [CharZero k]
    (x : continuousCohomology 1 (tateZ A L p))
    (hx : ∀ i, ContinuousCohomology.coeffMap (proj A L p i) 1 x = 0) : x = 0 := by
  obtain ⟨r, hr⟩ := AV.tate_card A (AlgebraicClosure L) p
  have hfin (i : ℕ) : Finite (continuousCohomology 0 (levelZ A L p i)) :=
    Finite.of_equiv _ (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
      (ContinuousCohomology.zeroIso (levelZ A L p i)).hom)).symm
  exact eq_zero_of_map_eq_zero_of_isInverseLimit (tateZ A L p) (levelZ A L p)
    (isFiniteDiscreteRep_levelZ A L p)
    (proj A L p) (step A L p)
    (TateModule.tateModuleTransition_surjective_of_natCard (Fact.out : p.Prime).ne_zero hr)
    (proj_step A L p) ⟨⟨rfl⟩, fun _ _ h ↦ TateModule.ext (congrFun h)⟩
    (fun y hy ↦ ⟨TateModule.mk y hy, fun _ ↦ rfl⟩) 0 hfin x hx

theorem coeffMap_proj_eq_zero_of_le {n N : ℕ} (h : n ≤ N)
    (x : continuousCohomology 1 (tateZ A L p))
    (hx : ContinuousCohomology.coeffMap (proj A L p N) 1 x = 0) :
    ContinuousCohomology.coeffMap (proj A L p n) 1 x = 0 := by
  induction N, h using Nat.le_induction with
  | base => exact hx
  | succ N _ ih =>
    refine ih ?_
    rw [← proj_step, ← LocalTate.coeffMap_coeffMap_apply, hx, map_zero]

/-- If the groups `H¹(G_L, A[p^n])` are finite of bounded order, then `H¹(G_L, T_pA)` is finite:
finitely many distinct classes are separated at one finite level
(`eq_zero_of_forall_proj_eq_zero_one`, `coeffMap_proj_eq_zero_of_le`). -/
theorem finite_tateRep_H1_of_forall_card_le [CharZero k]
    (hfin : ∀ n, Finite (continuousCohomology 1 (levelZ A L p n)))
    (B : ℕ) (hB : ∀ n, Nat.card (continuousCohomology 1 (levelZ A L p n)) ≤ B) :
    Finite (continuousCohomology 1 (tateRep A L p)) := by
  classical
  let H := continuousCohomology 1 (tateZ A L p)
  let c (n : ℕ) : H → continuousCohomology 1 (levelZ A L p n) :=
    ContinuousCohomology.coeffMap (proj A L p n) 1
  suffices Finite H from Finite.of_equiv _ (restrictScalarsIntEquiv (tateRep A L p) 1).toEquiv
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq H (B + 1)
  have hsep (x y : H) (hxy : x ≠ y) : ∃ n, c n (x - y) ≠ 0 := by
    by_contra h
    push Not at h
    exact hxy (sub_eq_zero.mp (eq_zero_of_forall_proj_eq_zero_one A L p _ h))
  let f (q : H × H) : ℕ := if h : q.1 ≠ q.2 then (hsep q.1 q.2 h).choose else 0
  let N := (s ×ˢ s).sup f
  have hinj : Function.Injective fun x : s ↦ c N x := by
    intro x y hxy
    by_contra hne
    have hne' : (x : H) ≠ y := fun h ↦ hne (Subtype.ext h)
    have hle : f (x, y) ≤ N := Finset.le_sup (Finset.mem_product.mpr ⟨x.2, y.2⟩)
    have hf : f (x, y) = (hsep x y hne').choose := by simp [f, hne']
    refine (hsep x y hne').choose_spec (coeffMap_proj_eq_zero_of_le A L p (hf ▸ hle) _ ?_)
    rw [map_sub, sub_eq_zero]
    exact hxy
  have := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs] at this
  have := this.trans (hB N)
  omega

end Limit

/-! ### The orders at the finite levels -/

section Local

variable {k : Type} [Field k] [CharZero k] (A : AbVar k) (F : Type) [Field F] [Algebra k F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  (p : ℕ) [Fact p.Prime]

/-- `H⁰(G_F, A[p^n]) = A(F)[p^n]` has order bounded independently of `n`. -/
theorem exists_card_H0_le :
    ∃ B : ℕ, ∀ n, Nat.card (continuousCohomology 0 (levelZ A F p n)) ≤ B := by
  obtain ⟨m, hm, hmx⟩ := exists_nsmul_eq_zero_local_torsion A F p
  let S := {x : A.Point F | m • x = 0}
  have : Finite S := (PowAPI.finite A F (Nat.pos_of_ne_zero hm)).to_subtype
  refine ⟨Nat.card S, fun n ↦ ?_⟩
  rw [Nat.card_congr (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
    (ContinuousCohomology.zeroIso (levelZ A F p n)).hom))]
  let v (t : (levelZ A F p n).ρ.invariants) : A.Point (AlgebraicClosure F) :=
    ((show TateModuleLevel p (A.Point (AlgebraicClosure F)) n from t.val) : A.Point _)
  have hd (t : (levelZ A F p n).ρ.invariants) : ∃ Q : A.Point F,
      A.map (toClosure k F) Q = v t :=
    A.descent _ fun σ ↦ congrArg Subtype.val (t.property σ)
  choose Q hQ using hd
  have hQS (t : (levelZ A F p n).ρ.invariants) : Q t ∈ S := by
    apply hmx n
    apply A.map_injective (toClosure k F)
    rw [map_nsmul, hQ, map_zero]
    exact AddSubgroup.torsionBy.nsmul_iff.mp
      (show TateModuleLevel p (A.Point (AlgebraicClosure F)) n from t.val).property
  refine Nat.card_le_card_of_injective (fun t ↦ (⟨Q t, hQS t⟩ : S)) fun t t' h ↦ ?_
  have h' : Q t = Q t' := congrArg Subtype.val h
  have hv : v t = v t' := by rw [← hQ, ← hQ, h']
  exact Subtype.ext (Subtype.ext hv)

/-- `H²(G_F, A[p^n])`, the character group of `A^∨(F)[p^n]` (`exists_dual_finite_tate_H2`), has
order bounded independently of `n`. -/
theorem exists_card_H2_le :
    ∃ B : ℕ, ∀ n, Nat.card (continuousCohomology 2 (levelZ A F p n)) ≤ B := by
  classical
  obtain ⟨D, hD⟩ := exists_dual_finite_tate_H2 A
  obtain ⟨m, hm, hmx⟩ := exists_nsmul_eq_zero_local_torsion D F p
  let S := {x : D.Point F | m • x = 0}
  have : Finite S := (PowAPI.finite D F (Nat.pos_of_ne_zero hm)).to_subtype
  let T := {u : AddCircle (1 : ℚ) | m • u = 0}
  have : Finite T := (AddCircle.finite_torsion (1 : ℚ) (Nat.pos_of_ne_zero hm)).to_subtype
  refine ⟨Nat.card (S → T), fun n ↦ ?_⟩
  obtain ⟨e⟩ := hD F p n
  rw [Nat.card_congr e.toEquiv]
  let M := TateModuleLevel p (D.Point F) n
  have hM (t : M) : m • t = 0 :=
    Subtype.ext (hmx n t.val (AddSubgroup.torsionBy.nsmul_iff.mp t.property))
  let r (φ : M →+ AddCircle (1 : ℚ)) (s : S) : T :=
    if h : p ^ n • (s : D.Point F) = 0 then
      ⟨φ ⟨s, AddSubgroup.torsionBy.nsmul_iff.mpr h⟩, by
        change m • φ _ = 0
        rw [← map_nsmul, hM, map_zero]⟩
    else ⟨0, smul_zero m⟩
  refine Nat.card_le_card_of_injective r fun φ ψ h ↦ AddMonoidHom.ext fun t ↦ ?_
  have ht : p ^ n • (t : D.Point F) = 0 := AddSubgroup.torsionBy.nsmul_iff.mp t.property
  have := congrArg Subtype.val (congrFun h ⟨t, hmx n t ht⟩)
  simpa [r, ht] using this

open scoped ValuativeRel in
/-- **The orders of `H¹(G_F, A[p^n])` are bounded** when the residue characteristic of `F` is
not `p`: `#H¹ = #H⁰ · #H²` by Tate's local Euler characteristic formula, and both factors are
bounded (`exists_card_H0_le`, `exists_card_H2_le`). -/
theorem exists_card_H1_le (hp : ((p : ℕ) : 𝓀[F]) ≠ 0) :
    ∃ B : ℕ, ∀ n, Nat.card (continuousCohomology 1 (levelZ A F p n)) ≤ B := by
  obtain ⟨ℓ, _, hℓ, _, _⟩ := exists_padicAlgebra_of_isNonarchimedeanLocalField F
  have hpℓ : p ≠ ℓ := fun h ↦ hp (h ▸ hℓ)
  obtain ⟨B₀, hB₀⟩ := exists_card_H0_le A F p
  obtain ⟨B₂, hB₂⟩ := exists_card_H2_le A F p
  refine ⟨B₀ * B₂, fun n ↦ ?_⟩
  have hM := isFiniteDiscreteRep_levelZ A F p n
  rw [card_continuousCohomology_one_padic ℓ F _ ⟨hM.finite, hM.discrete, hM.continuous_action⟩]
  have hv : padicValNat ℓ (Nat.card (levelZ A F p n)) = 0 := by
    rw [show Nat.card (levelZ A F p n) = _ from
      card_tateModuleLevel_eq A (AlgebraicClosure F) p n, ← pow_mul]
    refine padicValNat.eq_zero_of_not_dvd fun h ↦ hpℓ ?_
    exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).mp
      ((Fact.out : ℓ.Prime).dvd_of_dvd_pow h)).symm
  rw [hv, mul_zero, pow_zero, mul_one]
  exact Nat.mul_le_mul (hB₀ n) (hB₂ n)

end Local

end TateLevels

end

end SectionConjecture.Standard
