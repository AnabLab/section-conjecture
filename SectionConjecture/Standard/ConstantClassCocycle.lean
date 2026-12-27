import SectionConjecture.Standard.ConstantClassDuality

/-!
# Cocycles of functions that are trivial at every point come from constants

Let `L` be the geometric function field of a curve over a finite extension `k` of `ℚ_p`.
A locally constant cochain `f : Gal(K̄/k)² → Lˣ` trivial at every geometric point is the product
of a cochain of constants and a function coboundary (`exists_eq_constL_mul_funCob`).

Its divisor is a coboundary of degree-zero divisors. After making their classes torsion,
evaluation and the Weil pairing show that their cup product on Kummer cocycles factors through
the Brauer obstruction. Subtracting a multiple of the cocycle of a degree-one divisor makes the
pairing vanish; local duality then makes the remaining divisor-class cocycle a coboundary.
Lifting back to functions gives the required constant cochain.

This is the constant-class step in S. Lichtenbaum, *Duality theorems for curves over p-adic
fields*, Invent. Math. 7 (1969).
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti.AlgebraicGeometry AbelKummer ConstantExtension
open TauCeti.Divisor (principal degree eval IsUnitAtSupport)
open scoped TensorProduct

variable {k F Kb L : Type} [Field k] [Field F] [Algebra k F] [Field Kb] [Algebra k Kb]
  [Field L] [Algebra Kb L] [Algebra (Kb ⊗[k] F) L] [IsScalarTower Kb (Kb ⊗[k] F) L]
  [IsFractionRing (Kb ⊗[k] F) L] [IsAlgClosure k Kb] [CharZero k]
  {hL : TauCeti.IsFunctionField Kb L} {A : Type} [AddCommGroup A] [DistribMulAction Gal(Kb/k) A]

attribute [local instance] torsionByAction

/-- If `f` is trivial at every point, its divisor is the coboundary of `D_σ` with `n [D_σ] = 0`,
and `n E` is linearly equivalent to an invariant divisor, then the cup product of `[D_σ]` and the
Kummer cocycle `[σ E - E]` is a coboundary. -/
theorem isUnitCoboundary_unitCup_of_isTrivialAt [IsAlgClosed Kb] (hF : IsCurveFunctionField k F)
    (ab : AbelIso hL A)
    (hab : ∀ (σ : Gal(Kb/k)) (D : TauCeti.Divisor Kb L), degree D = 0 →
      abelSum ab.α (divAct F σ D) = σ • abelSum ab.α D)
    {n : ℕ} [NeZero (n : Kb)] {f : Gal(Kb/k) × Gal(Kb/k) → Lˣ} (hf : ∀ P, IsTrivialAt F f P)
    {D : Gal(Kb/k) → TauCeti.Divisor Kb L} (hDloc : IsLocallyConstant D)
    (hD0 : ∀ σ, degree (D σ) = 0)
    (hDf : ∀ σ τ, divAct F σ (D τ) - D (σ * τ) + D σ = principal hL (f (σ, τ)))
    {E : TauCeti.Divisor Kb L} (hE : degree E = 0) {φ : Lˣ}
    (hinv : ∀ σ : Gal(Kb/k), divAct F σ ((n : ℤ) • E + principal hL φ) =
      (n : ℤ) • E + principal hL φ)
    {a b : Gal(Kb/k) → AddSubgroup.torsionBy A (n : ℤ)}
    (ha : ∀ σ, (a σ : A) = abelSum ab.α (D σ))
    (hb : ∀ σ, (b σ : A) = σ • abelSum ab.α E - abelSum ab.α E) :
    IsUnitCoboundary (unitCup (ab.weilPairing n) a b) := by
  classical
  -- move the divisors `D_σ` away from the conjugates of `E` and `φ`
  have hfin1 := (isLocallyConstant_divAct F hF hL E).range_finite
  have hfin2 := (isLocallyConstant_divAct F hF hL (principal hL φ)).range_finite
  let T : Finset (TauCeti.Place Kb L) := hfin1.toFinset.biUnion Finsupp.support ∪
    hfin2.toFinset.biUnion Finsupp.support
  have hT1 (τ : Gal(Kb/k)) : (divAct F τ E).support ⊆ T :=
    (Finset.subset_biUnion_of_mem Finsupp.support (hfin1.mem_toFinset.mpr ⟨τ, rfl⟩)).trans
      Finset.subset_union_left
  have hT2 (τ : Gal(Kb/k)) : (divAct F τ (principal hL φ)).support ⊆ T :=
    (Finset.subset_biUnion_of_mem Finsupp.support (hfin2.mem_toFinset.mpr ⟨τ, rfl⟩)).trans
      Finset.subset_union_right
  have hmove (B : TauCeti.Divisor Kb L) : ∃ u : Lˣ, degree B = 0 →
      Disjoint (B + principal hL u).support T := by
    by_cases hB : degree B = 0
    · obtain ⟨B', hB', hcls, hdisj⟩ := WeilPairing.exists_cls_eq (WeilPairing.cls hL B hB) T
      obtain ⟨u, hu⟩ := (WeilPairing.cls_eq_cls_iff hB hB').mp hcls.symm
      exact ⟨u, fun _ ↦ by rwa [hu, add_sub_cancel]⟩
    · exact ⟨1, fun h ↦ (hB h).elim⟩
  choose U hU using hmove
  let u (σ : Gal(Kb/k)) : Lˣ := U (D σ)
  let D' (σ : Gal(Kb/k)) : TauCeti.Divisor Kb L := D σ + principal hL (u σ)
  have hu : IsLocallyConstant u := hDloc.comp U
  have hD'T (σ) : Disjoint (D' σ).support T := hU _ (hD0 σ)
  have hD'loc : IsLocallyConstant D' := hDloc.comp fun B ↦ B + principal hL (U B)
  have hD'0 (σ) : degree (D' σ) = 0 := by
    rw [map_add, hD0, TauCeti.Divisor.degree_principal, add_zero]
  have hD'f (σ τ) : divAct F σ (D' τ) - D' (σ * τ) + D' σ =
      principal hL ((f * funCob F u) (σ, τ)) := by
    rw [Pi.mul_apply, TauCeti.Divisor.principal_mul, principal_funCob, ← hDf]
    simp only [D', map_add]
    abel
  have hone (B : TauCeti.Divisor Kb L) : divAct F (1 : Gal(Kb/k)) B = B :=
    (divAct F (1 : Gal(Kb/k))).injective (by rw [← divAct_mul, mul_one])
  have hdisjf (p : Gal(Kb/k) × Gal(Kb/k)) :
      IsUnitAtSupport ((n : ℤ) • E + principal hL φ) ((f * funCob F u) p) := by
    obtain ⟨σ, τ⟩ := p
    have h1 (ρ) : Disjoint (D' ρ).support ((n : ℤ) • E + principal hL φ).support := by
      refine (hD'T ρ).mono_right (Finsupp.support_add.trans (Finset.union_subset
        (Finsupp.support_smul.trans ?_) ?_))
      · simpa only [hone] using hT1 1
      · simpa only [hone] using hT2 1
    rw [TauCeti.Divisor.isUnitAtSupport_iff_disjoint hL, ← hD'f]
    refine Disjoint.symm (Disjoint.mono_left Finsupp.support_add ?_)
    rw [Finset.disjoint_union_left]
    refine ⟨Disjoint.mono_left Finsupp.support_sub ?_, h1 σ⟩
    rw [Finset.disjoint_union_left]
    refine ⟨disjoint_divAct σ ?_, h1 _⟩
    rw [hinv]
    exact h1 τ
  have h1 := isUnitCoboundary_eval_of_invariant hF hL (fun P ↦ (hf P).mul_funCob hu) hinv hdisjf
  have h2 := isUnitCoboundary_eval_div_unitCup hF ab hab hD'loc hD'0 hD'f hE hinv
    (fun σ τ ↦ (hD'T σ).mono_right (hT1 τ))
    (fun σ τ ↦ (hD'T σ).mono_right (by
      rw [← divAct_principal F hL]
      exact hT2 τ)) (a := a) (b := b)
    (fun σ ↦ by rw [ha, map_add, ab.abelSum_principal, add_zero]) hb
  refine Eq.mp (congrArg _ (funext fun p ↦ ?_)) (h1.div h2)
  rw [Pi.div_apply, div_div_cancel]

/-- Over a finite extension of `ℚ_p`, a locally constant cochain trivial at every geometric
point is a cochain of constants times a coboundary, given Abel data with the stated invariant
cardinality bound. This is the constant-class conclusion of the Jacobian duality argument in
Lichtenbaum's *Duality theorems for curves over p-adic fields*. -/
theorem exists_eq_constL_mul_funCob (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (hF : IsCurveFunctionField k F) (ab : AbelIso hL A)
    (hab : ∀ (σ : Gal(Kb/k)) (D : TauCeti.Divisor Kb L), degree D = 0 →
      abelSum ab.α (divAct F σ D) = σ • abelSum ab.α D)
    (hA : ∀ x : A, IsLocallyConstant fun σ : Gal(Kb/k) ↦ σ • x)
    (hfin : ∀ n : ℕ, n ≠ 0 → Finite (AddSubgroup.torsionBy A (n : ℤ)))
    (hcard : ∀ n : ℕ, n ≠ 0 →
      Nat.card {x : FixedPoints.addSubgroup Gal(Kb/k) A // n • x = 0} ^ 2 *
        p ^ (Module.finrank ℚ_[p] k *
          padicValNat p (Nat.card (AddSubgroup.torsionBy A (n : ℤ)))) ≤
      Nat.card (FixedPoints.addSubgroup Gal(Kb/k) A ⧸
        (nsmulAddMonoidHom (α := FixedPoints.addSubgroup Gal(Kb/k) A) n).range) ^ 2)
    {f : Gal(Kb/k) × Gal(Kb/k) → Lˣ} (hfloc : IsLocallyConstant f)
    (hf : ∀ P, IsTrivialAt F f P) :
    ∃ (c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ) (ψ : Gal(Kb/k) → Lˣ), IsLocallyConstant c ∧
      IsLocallyConstant ψ ∧ ∀ q, f q = constL (c q) * funCob F ψ q := by
  classical
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  have : CharZero Kb := charZero_of_injective_algebraMap (algebraMap k Kb).injective
  let j : TauCeti.Divisor Kb L →+ A := abelSum ab.α
  have hj0 (h : Lˣ) : j (principal hL h) = 0 := ab.abelSum_principal h
  have hdeg0 (σ : Gal(Kb/k)) (D : TauCeti.Divisor Kb L) : degree (divAct F σ D - D) = 0 := by
    rw [map_sub, degree_divAct, sub_self]
  have hdiv {n : ℕ} (hn : n ≠ 0) (a : A) : ∃ b : A, n • b = a := by
    obtain ⟨y, hy⟩ := WeilPairing.exists_nsmul_eq hL hn (ab.equiv.symm a)
    exact ⟨ab.equiv y, by rw [← map_nsmul, hy, ab.equiv.apply_symm_apply]⟩
  -- the cocycle of divisor classes, and its order
  obtain ⟨D, hDloc, hD0, hDf⟩ := exists_divisor_cochain hF hL hfloc hf
  obtain ⟨N, hN, z, hz⟩ := exists_nsmul_eq_smul_sub (a := fun σ ↦ j (D σ)) (hDloc.comp j)
    fun σ τ ↦ by
      have h1 := congrArg j (hDf σ τ)
      rw [hj0, map_add, map_sub, show j (divAct F σ (D τ)) = _ from hab σ _ (hD0 τ)] at h1
      change j (D (σ * τ)) = j (D σ) + σ • j (D τ)
      rw [← sub_eq_zero, ← neg_eq_zero, ← h1]
      change _ = σ • j (D τ) - _ + _
      abel
  obtain ⟨P, D₀, hP, hD₀, hD₀inv⟩ := exists_invariant_degree_pos hF hL
  let n := N * P
  have hn : n ≠ 0 := mul_ne_zero hN hP
  have : NeZero n := ⟨hn⟩
  have : NeZero (n : Kb) := ⟨Nat.cast_ne_zero.mpr hn⟩
  have := hfin n hn
  -- make the cocycle of divisor classes `n`-torsion
  obtain ⟨w, hw⟩ := hdiv hN z
  obtain ⟨W, hW, hWw⟩ := ab.exists_abelSum w
  let D' (σ : Gal(Kb/k)) : TauCeti.Divisor Kb L := D σ - (divAct F σ W - W)
  have hD'loc : IsLocallyConstant D' := hDloc.sub
    ((isLocallyConstant_divAct F hF hL W).comp (· - W))
  have hD'0 (σ) : degree (D' σ) = 0 := by rw [map_sub, hD0, hdeg0, sub_zero]
  have hD'f (σ τ) : divAct F σ (D' τ) - D' (σ * τ) + D' σ = principal hL (f (σ, τ)) := by
    rw [← hDf]
    simp only [D', map_sub, divAct_mul]
    abel
  have hD'j (σ) : n • j (D' σ) = 0 := by
    have h1 : N • j (D' σ) = 0 := by
      have h2 : N • j (D σ) = σ • z - z := hz σ
      rw [map_sub, map_sub j (divAct F σ W), show j (divAct F σ W) = _ from hab σ _ hW,
        show abelSum ab.α W = w from hWw, nsmul_sub, nsmul_sub, h2,
        ← smul_comm σ N w, hw, sub_self]
    change (N * P) • _ = 0
    rw [mul_comm N P, mul_smul, h1, smul_zero]
  let a (σ : Gal(Kb/k)) : AddSubgroup.torsionBy A (n : ℤ) :=
    ⟨j (D' σ), AddSubgroup.torsionBy.nsmul_iff.mpr (hD'j σ)⟩
  have haloc : IsLocallyConstant a :=
    IsLocallyConstant.desc a (Subtype.val : _ → A) (hD'loc.comp j) Subtype.val_injective
  have hacoc (σ τ) : a (σ * τ) = a σ + σ • a τ := Subtype.ext (by
    have h1 := congrArg j (hD'f σ τ)
    rw [hj0, map_add, map_sub, show j (divAct F σ (D' τ)) = _ from hab σ _ (hD'0 τ)] at h1
    change j (D' (σ * τ)) = j (D' σ) + σ • j (D' τ)
    rw [← sub_eq_zero, ← neg_eq_zero, ← h1]
    change _ = σ • j (D' τ) - _ + _
    abel)
  -- a divisor of degree one whose `n`-th multiple has invariant class
  obtain ⟨R₀⟩ := TauCeti.Place.nonempty hL
  let R : TauCeti.Divisor Kb L := WeilDivisor.ofPoint R₀
  have hR : degree R = 1 := by
    rw [TauCeti.Divisor.degree_ofPoint, WeilPairing.degree_place hL]
    rfl
  obtain ⟨v, hv⟩ := hdiv hn (j ((N : ℤ) • D₀ - (n : ℤ) • R))
  obtain ⟨V, hV, hVv⟩ := ab.exists_abelSum v
  let D₁ := R + V
  have hD₁ : degree D₁ = 1 := by rw [map_add, hR, hV, add_zero]
  obtain ⟨h, hh⟩ : ∃ h : Lˣ, principal hL h = (n : ℤ) • D₁ - (N : ℤ) • D₀ := by
    refine ab.exists_principal _ ?_ ?_
    · rw [map_sub, map_zsmul, map_zsmul, hD₁, hD₀]
      simp only [n, smul_eq_mul]
      push_cast
      ring
    · have h4 : (n : ℤ) • D₁ - (N : ℤ) • D₀ = (n : ℤ) • V - ((N : ℤ) • D₀ - (n : ℤ) • R) := by
        simp only [D₁, smul_add]
        abel
      change j _ = 0
      rw [h4, map_sub, map_zsmul, show j V = v from hVv, natCast_zsmul, hv, sub_self]
  have hD₁inv (σ : Gal(Kb/k)) : ∃ g : Lˣ,
      principal hL g = divAct F σ ((n : ℤ) • D₁) - (n : ℤ) • D₁ := by
    refine ⟨funAct F σ h / h, ?_⟩
    rw [div_eq_mul_inv, TauCeti.Divisor.principal_mul, TauCeti.Divisor.principal_inv,
      ← divAct_principal F hL, hh, map_sub, map_zsmul (divAct F σ) (N : ℤ), hD₀inv]
    abel
  obtain ⟨r, d, hr⟩ := exists_isObstruction hF hL hD₁inv
  let b (σ : Gal(Kb/k)) : AddSubgroup.torsionBy A (n : ℤ) :=
    ⟨j (divAct F σ D₁ - D₁), AddSubgroup.torsionBy.nsmul_iff.mpr (by
      obtain ⟨g, hg⟩ := hD₁inv σ
      rw [← natCast_zsmul, ← map_zsmul, smul_sub, ← map_zsmul, ← hg, hj0])⟩
  have hbloc : IsLocallyConstant b := IsLocallyConstant.desc b (Subtype.val : _ → A)
    ((isLocallyConstant_divAct F hF hL D₁).comp fun B ↦ j (B - D₁)) Subtype.val_injective
  have hbcoc (σ τ) : b (σ * τ) = b σ + σ • b τ := Subtype.ext (by
    change j (divAct F (σ * τ) D₁ - D₁) = j (divAct F σ D₁ - D₁) + σ • j (divAct F τ D₁ - D₁)
    rw [show σ • j (divAct F τ D₁ - D₁) = j (divAct F σ _) from (hab σ _ (hdeg0 _ _)).symm,
      ← map_add, map_sub (divAct F σ), divAct_mul]
    exact congrArg j (by abel))
  -- cup products with Kummer cocycles as elements of `ℚ/ℤ`
  let := TauCeti.finiteExtensionValuativeRel ℚ_[p] k
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[p] k
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] k
  obtain ⟨I, hI⟩ := exists_unitCocycle_invariant k Kb
  let e := ab.weilPairing n
  have hM (x : AddSubgroup.torsionBy A (n : ℤ)) :
      IsLocallyConstant fun σ : Gal(Kb/k) ↦ σ • x :=
    IsLocallyConstant.desc _ (Subtype.val : _ → A) (hA x) Subtype.val_injective
  have he (σ : Gal(Kb/k)) (x y : AddSubgroup.torsionBy A (n : ℤ)) :
      ((Additive.toMul (e (σ • x) (σ • y)) : rootsOfUnity n Kb) : Kbˣ) =
        unitsAct σ (Additive.toMul (e x y) : rootsOfUnity n Kb) :=
    ab.weilPairing_transport n σ.toRingEquiv
      (extendConstants (E := F) (L := L) σ) (extendConstants_algebraMap_const σ)
      (DistribSMul.toAddMonoidHom A σ) (hab σ) x y
  let S := kummerCocycles k Kb A n
  have hmem {a : Gal(Kb/k) → AddSubgroup.torsionBy A (n : ℤ)} (ha : IsLocallyConstant a)
      (hac : ∀ σ τ, a (σ * τ) = a σ + σ • a τ) (s : S) : unitCup e a s ∈ unitCocycles k Kb :=
    unitCup_mem_unitCocycles e hM he ha hac (isLocallyConstant_of_mem_kummerCocycles hA s.2)
      (map_mul_of_mem_kummerCocycles s.2)
  let χ {a : Gal(Kb/k) → AddSubgroup.torsionBy A (n : ℤ)} (ha : IsLocallyConstant a)
      (hac : ∀ σ τ, a (σ * τ) = a σ + σ • a τ) : S →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.mk' (fun s ↦ I (Additive.ofMul ⟨unitCup e a s, hmem ha hac s⟩)) fun s t ↦ by
      rw [← map_add, ← ofMul_mul]
      congr 2
      refine Subtype.ext (funext fun q ↦ ?_)
      change ((Additive.toMul (e (a q.1) (q.1 • (s.1 q.2 + t.1 q.2))) :
        rootsOfUnity n Kb) : Kbˣ) = _
      rw [smul_add, map_add]
      rfl
  have hχ {a : Gal(Kb/k) → AddSubgroup.torsionBy A (n : ℤ)} (ha : IsLocallyConstant a)
      (hac : ∀ σ τ, a (σ * τ) = a σ + σ • a τ) (s : S) :
      χ ha hac s = 0 ↔ IsUnitCoboundary (unitCup e a s) := hI _
  obtain ⟨m, hm⟩ := exists_eq_zsmul_of_ker_le hn (χ haloc hacoc) (χ hbloc hbcoc) (fun s ↦ by
      rw [← map_nsmul]
      have h1 : n • s = 0 := Subtype.ext (funext fun σ ↦ Subtype.ext
        (AddSubgroup.torsionBy.nsmul_iff.mp (s.1 σ).2))
      rw [h1, map_zero]) fun s hs ↦ by
    rw [hχ hbloc hbcoc] at hs
    rw [hχ haloc hacoc]
    obtain ⟨x, hx, hsx⟩ := s.2
    obtain ⟨E, hE, hEx, hdisj⟩ := exists_abelSum_eq_disjoint hF ab D₁ x
    have hnE : degree ((n : ℤ) • E) = 0 := by rw [map_zsmul, hE, smul_zero]
    obtain ⟨g, c, hg⟩ := exists_isObstruction hF hL (D := (n : ℤ) • E) fun σ ↦
      ab.exists_principal _ (hdeg0 _ _) (by
        rw [map_sub, hab σ _ hnE, map_zsmul, natCast_zsmul, hEx, hx, sub_self])
    have hsE (σ) : (s.1 σ : A) = σ • abelSum ab.α E - abelSum ab.α E := by rw [hsx, hEx]
    have h1 := isUnitCoboundary_div_unitCup hF ab hab hr hg hE hdisj (a := b) (fun _ ↦ rfl) hsE
    have h2 : IsUnitCoboundary c := by
      have h3 := h1.div (isUnitCoboundary_one.div hs)
      refine Eq.mp (congrArg _ (funext fun q ↦ ?_)) h3
      simp only [Pi.div_apply, Pi.one_apply, hD₁, zpow_one]
      exact (div_div_div_cancel_right ..).trans (div_one _)
    obtain ⟨φ, hφ⟩ := hg.exists_invariant h2
    exact isUnitCoboundary_unitCup_of_isTrivialAt hF ab hab hf hD'loc hD'0 hD'f hE hφ
      (fun _ ↦ rfl) hsE
  -- the difference is orthogonal to the Kummer cocycles
  have hsmul (σ : Gal(Kb/k)) (m : ℤ) (x : AddSubgroup.torsionBy A (n : ℤ)) :
      σ • m • x = m • σ • x := map_zsmul (DistribSMul.toAddMonoidHom _ σ) m x
  have hdloc : IsLocallyConstant (a - m • b) := haloc.sub (hbloc.comp (m • ·))
  have hdcoc (σ τ) : (a - m • b) (σ * τ) = (a - m • b) σ + σ • (a - m • b) τ := by
    simp only [Pi.sub_apply, Pi.smul_apply, hacoc, hbcoc, smul_sub, zsmul_add, hsmul]
    abel
  obtain ⟨x, -, hx⟩ := mem_kummerCocycles_of_forall_isUnitCoboundary p hF ab hab hA (hcard n hn)
    hdloc hdcoc fun s hs ↦ by
      rw [← hχ hdloc hdcoc ⟨s, hs⟩]
      have h1 : χ hdloc hdcoc ⟨s, hs⟩ = χ haloc hacoc ⟨s, hs⟩ - m • χ hbloc hbcoc ⟨s, hs⟩ := by
        change I _ = I _ - m • I _
        rw [← map_zsmul, ← map_sub, ← ofMul_zpow, ← ofMul_div]
        congr 2
        refine Subtype.ext (funext fun q ↦ ?_)
        change ((Additive.toMul (e (a q.1 - m • b q.1) (q.1 • s q.2)) :
          rootsOfUnity n Kb) : Kbˣ) = _
        rw [map_sub, map_zsmul]
        rfl
      rw [h1, hm, sub_self]
  -- so `D_σ` is the coboundary of a divisor, up to principal divisors
  obtain ⟨E, hE, hEx⟩ := ab.exists_abelSum x
  let Z := W + m • D₁ + E
  have hZ (B : TauCeti.Divisor Kb L) : ∃ u : Lˣ,
      degree B = 0 → j B = 0 → principal hL u = B := by
    by_cases h : degree B = 0 ∧ j B = 0
    · obtain ⟨u, hu⟩ := ab.exists_principal B h.1 h.2
      exact ⟨u, fun _ _ ↦ hu⟩
    · exact ⟨1, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  choose U hU using hZ
  let ψ (σ : Gal(Kb/k)) : Lˣ := U (D σ - (divAct F σ Z - Z))
  have hψloc : IsLocallyConstant ψ := (hDloc.sub
    ((isLocallyConstant_divAct F hF hL Z).comp (· - Z))).comp U
  have hψ (σ) : principal hL (ψ σ) = D σ - (divAct F σ Z - Z) := by
    refine hU _ (by rw [map_sub, hD0, hdeg0, sub_zero]) ?_
    have h1 : j (D' σ) - m • j (divAct F σ D₁ - D₁) = σ • x - x := hx σ
    have h2 : D σ - (divAct F σ Z - Z) =
        (D' σ - m • (divAct F σ D₁ - D₁)) - (divAct F σ E - E) := by
      simp only [Z, D', map_add, map_zsmul, smul_sub]
      abel
    rw [h2, map_sub, map_sub j (D' σ), map_zsmul, h1, map_sub j (divAct F σ E),
      show j (divAct F σ E) = _ from hab σ _ hE,
      show abelSum ab.α E = x from hEx, sub_self]
  have hc (q) : ∃ c : Kbˣ, f q = constL c * funCob F ψ q := by
    obtain ⟨σ, τ⟩ := q
    refine exists_constL_mul_eq (hL := hL) ?_
    rw [principal_funCob, hψ, hψ, hψ, ← hDf, map_sub, map_sub, divAct_mul]
    abel
  choose c hc using hc
  refine ⟨c, ψ, ?_, hψloc, hc⟩
  refine IsLocallyConstant.desc c (constL (L := L)) ?_ constL_injective
  rw [show (constL (L := L) ∘ c) = f / funCob F ψ from funext fun q ↦ by
    rw [Pi.div_apply, hc q, mul_div_cancel_right]
    rfl]
  exact hfloc.div (isLocallyConstant_funCob hψloc)

end SectionConjecture.Standard
