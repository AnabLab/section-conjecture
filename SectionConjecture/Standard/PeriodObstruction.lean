import SectionConjecture.Standard.ObstructionCup
import SectionConjecture.Standard.IsotropicCocycles
import SectionConjecture.Standard.AbelIso

/-!
# The period divides every integer killing the obstructions of degree zero

Let `X` be a curve over a finite extension `k` of `ℚ_p`, and `t` an integer such that `t b = 0` for
the Brauer obstruction `b` of every invariant divisor class of degree zero. Then `X` has an
invariant divisor class of degree `t` (`exists_invariant_degree_of_isUnitCoboundary_pow`): this is
the part of Lichtenbaum's duality theorem (S. Lichtenbaum, *Duality theorems for curves over
p-adic fields*, Invent. Math. 7 (1969), 120–136, Theorem 3; J. Stix, *On the period-index problem in
light of the section conjecture*, arXiv:0802.4125, Theorem 9) that the period–index relation needs.

Proof. Let `n > 0` be the degree of an invariant class. As `Pic⁰(X_{K̄})` is divisible, there is a
divisor `D` of degree one such that the class of `n D` is invariant. By
`IsObstruction.isUnitCoboundary_cup`, the cocycle `a_σ = [σ D - D]` in `Pic⁰(X_{K̄})[n]` pairs with
the Kummer cocycle of an invariant class `x` of degree zero to the obstruction of `x`. So `t a` is
orthogonal to all Kummer cocycles. These form an isotropic group, which is its own annihilator by
local duality and a count of orders (`mem_of_forall_isUnitCoboundary_cup`). Thus `t a` is the Kummer
cocycle of some class `[E]`, and the class of `t D - E` is invariant.

The group `Pic⁰(X_{K̄})` is described by Abel data `ab : AbelIso hL A` with values in a Galois module
`A`; for the Jacobian these are the points over `K̄`.
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti.AlgebraicGeometry AbelKummer ConstantExtension
open TauCeti.Divisor (principal degree eval)
open scoped TensorProduct

section Closure

variable {k Kb : Type} [Field k] [Field Kb] [Algebra k Kb]
  {c c' : Gal(Kb/k) × Gal(Kb/k) → Kbˣ}

theorem IsUnitCoboundary.div (h : IsUnitCoboundary c) (h' : IsUnitCoboundary c') :
    IsUnitCoboundary (c / c') := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨b', hb', h'⟩ := h'
  refine ⟨b / b', hb.div hb', fun σ τ ↦ ?_⟩
  simp only [Pi.div_apply, map_div, div_mul_div_comm, h, h']

theorem IsUnitCoboundary.pow (h : IsUnitCoboundary c) (t : ℕ) : IsUnitCoboundary (c ^ t) := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨b ^ t, hb.comp (· ^ t), fun σ τ ↦ ?_⟩
  simp only [Pi.pow_apply, map_pow, ← mul_pow, h]

theorem isUnitCoboundary_one : IsUnitCoboundary (1 : Gal(Kb/k) × Gal(Kb/k) → Kbˣ) :=
  ⟨1, IsLocallyConstant.const _, fun σ τ ↦ by simp⟩

end Closure

/-- The Galois action on the `n`-torsion of a Galois module. -/
@[implicit_reducible]
def torsionByAction (G A : Type*) [Monoid G] [AddCommGroup A] [DistribMulAction G A] (n : ℕ) :
    DistribMulAction G (AddSubgroup.torsionBy A (n : ℤ)) where
  smul g x := torsionMap (DistribSMul.toAddMonoidHom A g) n x
  one_smul x := Subtype.ext (one_smul G (x : A))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : A))
  smul_zero _ := map_zero _
  smul_add _ x y := map_add _ x y

variable {k F Kb L : Type} [Field k] [Field F] [Algebra k F] [Field Kb] [Algebra k Kb]
  [Field L] [Algebra Kb L] [Algebra (Kb ⊗[k] F) L] [IsScalarTower Kb (Kb ⊗[k] F) L]
  [IsFractionRing (Kb ⊗[k] F) L] [IsAlgClosure k Kb] [CharZero k]
  {hL : TauCeti.IsFunctionField Kb L}

/-- Every class of degree zero contains a divisor disjoint from all conjugates of a given one. -/
theorem exists_abelSum_eq_disjoint (hF : IsCurveFunctionField k F) {A : Type} [AddCommGroup A]
    (ab : AbelIso hL A) (D : TauCeti.Divisor Kb L) (x : A) :
    ∃ E : TauCeti.Divisor Kb L, degree E = 0 ∧ abelSum ab.α E = x ∧
      ∀ σ τ : Gal(Kb/k), Disjoint (divAct F σ D).support (divAct F τ E).support := by
  classical
  have hfin := (isLocallyConstant_divAct F hF hL D).range_finite
  obtain ⟨E, hE, hEx, hdisj⟩ := WeilPairing.exists_cls_eq (ab.equiv.symm x)
    (hfin.toFinset.biUnion Finsupp.support)
  refine ⟨E, hE, ?_, fun σ τ ↦ ?_⟩
  · rw [← ab.equiv_cls E hE, hEx, ab.equiv.apply_symm_apply]
  · have h1 : Disjoint (divAct F (τ⁻¹ * σ) D).support E.support :=
      (hdisj.mono_right (Finset.subset_biUnion_of_mem Finsupp.support
        (hfin.mem_toFinset.mpr ⟨τ⁻¹ * σ, rfl⟩))).symm
    have h2 := WeilPairing.disjoint_transport (σ := τ.toRingEquiv)
      (τ := extendConstants (E := F) (L := L) τ) (hστ := extendConstants_algebraMap_const τ) h1
    have h3 : divAct F τ (divAct F (τ⁻¹ * σ) D) = divAct F σ D := by
      rw [← divAct_mul, mul_inv_cancel_left]
    rw [← h3]
    exact h2

variable {A : Type} [AddCommGroup A] [DistribMulAction Gal(Kb/k) A]

/-- **An integer that kills the obstructions of degree zero is the degree of an invariant class.** -/
theorem exists_invariant_degree_of_isUnitCoboundary_pow (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] (hF : IsCurveFunctionField k F) (ab : AbelIso hL A)
    (hab : ∀ (σ : Gal(Kb/k)) (D : TauCeti.Divisor Kb L), degree D = 0 →
      abelSum ab.α (divAct F σ D) = σ • abelSum ab.α D)
    (hA : ∀ x : A, IsLocallyConstant fun σ : Gal(Kb/k) ↦ σ • x)
    {n : ℕ} (hn : n ≠ 0) [Finite (AddSubgroup.torsionBy A (n : ℤ))]
    (hcard : Nat.card {x : FixedPoints.addSubgroup Gal(Kb/k) A // n • x = 0} ^ 2 *
        p ^ (Module.finrank ℚ_[p] k *
          padicValNat p (Nat.card (AddSubgroup.torsionBy A (n : ℤ)))) ≤
      Nat.card (FixedPoints.addSubgroup Gal(Kb/k) A ⧸
        (nsmulAddMonoidHom (α := FixedPoints.addSubgroup Gal(Kb/k) A) n).range) ^ 2)
    {D₀ : TauCeti.Divisor Kb L} (hD₀ : degree D₀ = n)
    (hinv : ∀ σ : Gal(Kb/k), ∃ f : Lˣ, principal hL f = divAct F σ D₀ - D₀) {t : ℕ}
    (ht : ∀ (E : TauCeti.Divisor Kb L) (g : Gal(Kb/k) → Lˣ) (c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ),
      degree E = 0 → IsObstruction F hL E g c → IsUnitCoboundary (c ^ t)) :
    ∃ D : TauCeti.Divisor Kb L, degree D = t ∧
      ∀ σ : Gal(Kb/k), ∃ f : Lˣ, principal hL f = divAct F σ D - D := by
  classical
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  have : CharZero Kb := charZero_of_injective_algebraMap (algebraMap k Kb).injective
  have : NeZero n := ⟨hn⟩
  have : NeZero (n : Kb) := ⟨Nat.cast_ne_zero.mpr hn⟩
  let G := Gal(Kb/k)
  let M := AddSubgroup.torsionBy A (n : ℤ)
  let : DistribMulAction G M := torsionByAction G A n
  have hsmul (σ : G) (x : M) : ((σ • x : M) : A) = σ • (x : A) := rfl
  let j : TauCeti.Divisor Kb L →+ A := abelSum ab.α
  have hdiv (a : A) : ∃ b : A, n • b = a := by
    obtain ⟨y, hy⟩ := WeilPairing.exists_nsmul_eq hL hn (ab.equiv.symm a)
    exact ⟨ab.equiv y, by rw [← map_nsmul, hy, ab.equiv.apply_symm_apply]⟩
  have hprin (D : TauCeti.Divisor Kb L) (hD : degree D = 0) (h : j D = 0) :
      ∃ f : Lˣ, principal hL f = D := ab.exists_principal D hD h
  have hj0 (f : Lˣ) : j (principal hL f) = 0 := ab.abelSum_principal f
  have hdeg (σ : G) (D : TauCeti.Divisor Kb L) : degree (divAct F σ D) = degree D :=
    degree_divAct ..
  have hdeg0 (σ : G) (D : TauCeti.Divisor Kb L) : degree (divAct F σ D - D) = 0 := by
    rw [map_sub, hdeg, sub_self]
  -- the class of `n E` is invariant when `n • j E` is
  have hinvE (E : TauCeti.Divisor Kb L) (hE : degree E = 0) (h : ∀ σ : G, σ • n • j E = n • j E) :
      ∃ (g : G → Lˣ) (c : G × G → Kbˣ), IsObstruction F hL ((n : ℤ) • E) g c := by
    refine exists_isObstruction hF hL fun σ ↦ hprin _ (hdeg0 _ _) ?_
    have h1 : degree ((n : ℤ) • E) = 0 := by rw [map_zsmul, hE, smul_zero]
    rw [map_sub, show j (divAct F σ ((n : ℤ) • E)) = _ from hab σ _ h1, map_zsmul, natCast_zsmul,
      show abelSum ab.α E = j E from rfl, h, sub_self]
  -- the pairing on representatives
  have hpair (D E : TauCeti.Divisor Kb L) (r g : G → Lˣ) (d c : G × G → Kbˣ)
      (hr : IsObstruction F hL ((n : ℤ) • D) r d) (hg : IsObstruction F hL ((n : ℤ) • E) g c)
      (hE : degree E = 0)
      (hdisj : ∀ σ τ : G, Disjoint (divAct F σ D).support (divAct F τ E).support)
      (a b : G → M) (ha : ∀ σ, (a σ : A) = j (divAct F σ D - D))
      (hb : ∀ σ, (b σ : A) = σ • j E - j E) :
      IsUnitCoboundary fun p ↦ c p ^ degree D / unitCup (ab.weilPairing n) a b p := by
    have hone (B : TauCeti.Divisor Kb L) : divAct F (1 : G) B = B :=
      (divAct F (1 : G)).injective (by rw [← divAct_mul, mul_one])
    have key (p : G × G) : unitCup (ab.weilPairing n) a b p =
        eval (divAct F p.1 (divAct F p.2 E - E)) (r p.1) /
          eval (divAct F p.1 D - D) (funAct F p.1 (g p.2)) := by
      obtain ⟨σ, τ⟩ := p
      have hadm : WeilPairing.Admissible hL n (divAct F σ D - D)
          (divAct F σ (divAct F τ E - E)) (r σ) (funAct F σ (g τ)) := by
        refine ⟨hdeg0 _ _, by rw [hdeg, hdeg0], ?_, ?_, ?_⟩
        · rw [hr.principal_eq, map_zsmul, smul_sub]
        · rw [← divAct_principal F hL, hg.principal_eq, map_zsmul, ← smul_sub, map_zsmul]
        · rw [map_sub, ← divAct_mul]
          have h1 (ρ : G) : Disjoint D.support (divAct F ρ E).support := by
            simpa only [hone] using hdisj 1 ρ
          refine Disjoint.mono Finsupp.support_sub Finsupp.support_sub ?_
          rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
          exact ⟨⟨hdisj _ _, hdisj _ _⟩, h1 _, h1 _⟩
      refine WeilPairing.weilPairing_eq hadm ?_ ?_
      · apply ab.equiv.injective
        rw [ab.equiv_cls]
        exact (ha σ).symm.trans (ab.equiv.apply_symm_apply _).symm
      · apply ab.equiv.injective
        rw [ab.equiv_cls]
        refine Eq.trans ?_ (ab.equiv.apply_symm_apply _).symm
        change _ = σ • (b τ : A)
        rw [hb, hab σ _ (hdeg0 _ _), map_sub, hab τ _ hE]
    simp only [key]
    exact IsObstruction.isUnitCoboundary_cup hF hr hg hE hdisj
  -- a divisor of degree one whose `n`-th multiple has invariant class
  obtain ⟨R₀⟩ := TauCeti.Place.nonempty hL
  let R : TauCeti.Divisor Kb L := WeilDivisor.ofPoint R₀
  have hR : degree R = 1 := by
    rw [TauCeti.Divisor.degree_ofPoint, WeilPairing.degree_place hL]
    rfl
  obtain ⟨w, hw⟩ := hdiv (j (D₀ - (n : ℤ) • R))
  obtain ⟨W, hW, hWw⟩ := ab.exists_abelSum w
  let D := R + W
  have hD : degree D = 1 := by rw [map_add, hR, hW, add_zero]
  have hDinv (σ : G) : ∃ f : Lˣ, principal hL f = divAct F σ ((n : ℤ) • D) - (n : ℤ) • D := by
    have h1 : degree ((n : ℤ) • D - D₀) = 0 := by
      rw [map_sub, map_zsmul, hD, hD₀, smul_eq_mul, mul_one, sub_self]
    have h2 : j ((n : ℤ) • D - D₀) = 0 := by
      have h3 : j W = w := hWw
      have h4 : (n : ℤ) • D - D₀ = (n : ℤ) • W - (D₀ - (n : ℤ) • R) := by
        simp only [D, smul_add]
        abel
      rw [h4, map_sub, map_zsmul, h3, natCast_zsmul, hw, sub_self]
    obtain ⟨f, hf⟩ := hinv σ
    refine hprin _ (hdeg0 _ _) ?_
    have h4 : divAct F σ ((n : ℤ) • D) - (n : ℤ) • D =
        (divAct F σ ((n : ℤ) • D - D₀) - ((n : ℤ) • D - D₀)) + (divAct F σ D₀ - D₀) := by
      rw [map_sub]
      abel
    rw [h4, map_add, ← hf, hj0, map_sub, show j (divAct F σ _) = _ from hab σ _ h1,
      show abelSum ab.α ((n : ℤ) • D - D₀) = 0 from h2, smul_zero, sub_zero, add_zero]
  obtain ⟨r, d, hr⟩ := exists_isObstruction hF hL hDinv
  let a : G → M := fun σ ↦ ⟨j (divAct F σ D - D), AddSubgroup.torsionBy.nsmul_iff.mpr (by
    obtain ⟨f, hf⟩ := hDinv σ
    rw [← natCast_zsmul, ← map_zsmul, smul_sub, ← map_zsmul, ← hf, hj0])⟩
  have haloc : IsLocallyConstant a := IsLocallyConstant.desc a (Subtype.val : M → A)
    ((isLocallyConstant_divAct F hF hL D).comp fun D' ↦ j (D' - D)) Subtype.val_injective
  have hacoc (σ τ : G) : a (σ * τ) = a σ + σ • a τ := Subtype.ext (by
    change j (divAct F (σ * τ) D - D) = j (divAct F σ D - D) + σ • j (divAct F τ D - D)
    rw [show σ • j (divAct F τ D - D) = j (divAct F σ _) from (hab σ _ (hdeg0 _ _)).symm,
      ← map_add, map_sub (divAct F σ), divAct_mul]
    exact congrArg j (by abel))
  -- the Kummer cocycles
  let S : AddSubgroup (G → M) :=
    { carrier := {s | ∃ x : A, (∀ σ : G, σ • n • x = n • x) ∧ ∀ σ, (s σ : A) = σ • x - x}
      zero_mem' := ⟨0, fun σ ↦ by simp only [smul_zero], fun σ ↦ by
        simp only [smul_zero, sub_zero]; rfl⟩
      add_mem' := by
        rintro s s' ⟨x, hx, hs⟩ ⟨x', hx', hs'⟩
        refine ⟨x + x', fun σ ↦ by rw [nsmul_add, smul_add, hx, hx'], fun σ ↦ ?_⟩
        change (s σ : A) + (s' σ : A) = _
        rw [hs, hs', smul_add]
        abel
      neg_mem' := by
        rintro s ⟨x, hx, hs⟩
        refine ⟨-x, fun σ ↦ by rw [smul_neg n, smul_neg, hx], fun σ ↦ ?_⟩
        change -(s σ : A) = _
        rw [hs, smul_neg]
        abel }
  have hkum (x : A) (hx : ∀ σ : G, σ • n • x = n • x) :
      ∃ s ∈ S, ∀ σ, (s σ : A) = σ • x - x :=
    ⟨fun σ ↦ ⟨σ • x - x, AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [nsmul_sub, ← hx σ, smul_comm σ n x, sub_self])⟩, ⟨x, hx, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩
  have horth (D' : TauCeti.Divisor Kb L) (r' : G → Lˣ) (d' : G × G → Kbˣ)
      (hr' : IsObstruction F hL ((n : ℤ) • D') r' d') (a' : G → M)
      (ha' : ∀ σ, (a' σ : A) = j (divAct F σ D' - D')) (s : G → M) (hs : s ∈ S) :
      ∃ c : G × G → Kbˣ, IsUnitCoboundary (c ^ t) ∧
        IsUnitCoboundary fun p ↦ c p ^ degree D' / unitCup (ab.weilPairing n) a' s p := by
    obtain ⟨x, hx, hsx⟩ := hs
    obtain ⟨E, hE, hEx, hdisj⟩ := exists_abelSum_eq_disjoint hF ab D' x
    have hEx' : j E = x := hEx
    obtain ⟨g, c, hg⟩ := hinvE E hE (by rwa [hEx'])
    refine ⟨c, ht _ g c (by rw [map_zsmul, hE, smul_zero]) hg, ?_⟩
    exact hpair D' E r' g d' c hr' hg hE hdisj a' s ha' fun σ ↦ by rw [hsx, hEx']
  let Q := FixedPoints.addSubgroup Gal(Kb/k) A
  have hι (q : Q ⧸ (nsmulAddMonoidHom (α := Q) n).range) :
      ∃ (y : Q) (x : A) (s : G → M), (QuotientAddGroup.mk y = q) ∧ n • x = y ∧ s ∈ S ∧
        ∀ σ, (s σ : A) = σ • x - x := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨x, hx⟩ := hdiv y
    obtain ⟨s, hs, hsx⟩ := hkum x fun σ ↦ by rw [hx]; exact y.2 σ
    exact ⟨y, x, s, rfl, hx, hs, hsx⟩
  choose y x s hyq hxy hsS hsx using hι
  have hfixcard : Nat.card {x : M // ∀ σ : G, σ • x = x} = Nat.card {x : Q // n • x = 0} :=
    Nat.card_congr
      { toFun x := ⟨⟨x.1, fun σ ↦ congrArg Subtype.val (x.2 σ)⟩,
          Subtype.ext (AddSubgroup.torsionBy.nsmul_iff.mp x.1.2)⟩
        invFun x := ⟨⟨x.1, AddSubgroup.torsionBy.nsmul_iff.mpr (congrArg Subtype.val x.2)⟩,
          fun σ ↦ Subtype.ext (x.1.2 σ)⟩
        left_inv _ := rfl
        right_inv _ := rfl }
  have hfinQ : Finite (Q ⧸ (nsmulAddMonoidHom (α := Q) n).range) := by
    refine Nat.finite_of_card_ne_zero fun h ↦ ?_
    rw [h, ← hfixcard, zero_pow two_ne_zero, Nat.le_zero, Nat.mul_eq_zero] at hcard
    have h1 : 0 < Nat.card {x : M // ∀ σ : G, σ • x = x} :=
      have : Nonempty {x : M // ∀ σ : G, σ • x = x} := ⟨⟨0, fun σ ↦ smul_zero σ⟩⟩
      Nat.card_pos
    exact hcard.elim (pow_ne_zero _ h1.ne') (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hSmem : t • a ∈ S := by
    refine mem_of_forall_isUnitCoboundary_cup (k := k) (Kb := Kb) (M := M) ?_ (ab.weilPairing n) ?_
      p (ab.weilPairing_nondegenerate n) ?_ S ?_ ?_ ?_ s hsS ?_ ?_ ?_ ?_ ?_
    · exact fun x ↦ IsLocallyConstant.desc _ (Subtype.val : M → A) (hA x) Subtype.val_injective
    · exact fun σ x y ↦ ab.weilPairing_transport n σ.toRingEquiv
        (extendConstants (E := F) (L := L) σ) (extendConstants_algebraMap_const σ)
        (DistribSMul.toAddMonoidHom A σ) (hab σ) x y
    · intro y h
      refine ab.weilPairing_nondegenerate n y fun x ↦ ?_
      have h1 := ab.weilPairing_self n (x + y)
      rwa [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
        ab.weilPairing_self, ab.weilPairing_self, h x, zero_add, zero_add, add_zero] at h1
    · rintro s ⟨x, hx, hs⟩
      refine ⟨IsLocallyConstant.desc _ (Subtype.val : M → A) ?_ Subtype.val_injective,
        fun σ τ ↦ Subtype.ext ?_⟩
      · rw [show (Subtype.val ∘ s : G → A) = fun σ ↦ σ • x - x from funext hs]
        exact (hA x).comp (· - x)
      · change (s (σ * τ) : A) = (s σ : A) + σ • (s τ : A)
        rw [hs, hs, hs, smul_sub, mul_smul]
        abel
    · intro t
      refine ⟨t, fun σ ↦ ?_, fun σ ↦ rfl⟩
      rw [AddSubgroup.torsionBy.nsmul_iff.mp t.2, smul_zero]
    · intro s₁ hs₁ s₂ hs₂
      obtain ⟨x₁, hx₁, hsx₁⟩ := id hs₁
      obtain ⟨D', hD', hDx⟩ := ab.exists_abelSum x₁
      have hDx' : j D' = x₁ := hDx
      obtain ⟨r', d', hr'⟩ := hinvE D' hD' (by rwa [hDx'])
      obtain ⟨c, -, hc⟩ := horth D' r' d' hr' s₁ (fun σ ↦ by
        rw [hsx₁, map_sub, show j (divAct F σ D') = _ from hab σ _ hD', ← hDx']) s₂ hs₂
      have h1 := isUnitCoboundary_one.div hc
      rw [hD'] at h1
      refine Eq.mp (congrArg _ (funext fun p ↦ ?_)) h1
      simp only [Pi.div_apply, Pi.one_apply, zpow_zero, one_div, inv_inv]
    · rintro q q' ⟨u, hu⟩
      rw [← hyq q, ← hyq q', QuotientAddGroup.eq]
      have h1 (σ : G) : σ • (x q' - x q + u) = x q' - x q + u := by
        have h2 := congrArg (Subtype.val : M → A) (hu σ)
        change (s q σ : A) - (s q' σ : A) = σ • (u : A) - (u : A) at h2
        rw [hsx, hsx] at h2
        rw [smul_add, smul_sub]
        rw [← sub_eq_zero] at h2 ⊢
        rw [← neg_eq_zero, ← h2]
        abel
      refine ⟨⟨x q' - x q + u, h1⟩, Subtype.ext ?_⟩
      change n • (x q' - x q + (u : A)) = -(y q : A) + y q'
      rw [nsmul_add, nsmul_sub, hxy, hxy, AddSubgroup.torsionBy.nsmul_iff.mp u.2]
      abel
    · rw [hfixcard]
      exact hcard
    · exact haloc.comp (t • ·)
    · intro σ τ
      change t • a (σ * τ) = t • a σ + σ • t • a τ
      rw [hacoc, nsmul_add]
      congr 1
      exact (map_nsmul (DistribSMul.toAddMonoidHom M σ) t (a τ)).symm
    · intro s hs
      obtain ⟨c, hct, hc⟩ := horth D r d hr a (fun _ ↦ rfl) s hs
      have h1 := hct.div (hc.pow t)
      refine Eq.mp (congrArg _ (funext fun p ↦ ?_)) h1
      have h2 : unitCup (ab.weilPairing n) (t • a) s p = unitCup (ab.weilPairing n) a s p ^ t := by
        change ((Additive.toMul (ab.weilPairing n (t • a p.1) (p.1 • s p.2)) :
          rootsOfUnity n Kb) : Kbˣ) = _
        rw [map_nsmul]
        rfl
      rw [h2, Pi.div_apply, Pi.pow_apply, Pi.pow_apply, hD, zpow_one, div_pow, div_div_cancel]
  -- the invariant class of degree `t`
  obtain ⟨z, -, hz⟩ := hSmem
  obtain ⟨E, hE, hEz⟩ := ab.exists_abelSum z
  have hEz' : j E = z := hEz
  refine ⟨(t : ℤ) • D - E, ?_, fun σ ↦ hprin _ (hdeg0 _ _) ?_⟩
  · rw [map_sub, map_zsmul, hD, hE, smul_eq_mul, mul_one, sub_zero]
  · have h1 : t • j (divAct F σ D - D) = σ • z - z := hz σ
    have h2 : divAct F σ ((t : ℤ) • D - E) - ((t : ℤ) • D - E) =
        (t : ℤ) • (divAct F σ D - D) - (divAct F σ E - E) := by
      rw [map_sub, map_zsmul, smul_sub]
      abel
    rw [h2, map_sub, map_zsmul, natCast_zsmul, h1, map_sub j (divAct F σ E),
      show j (divAct F σ E) = _ from hab σ _ hE, show abelSum ab.α E = z from hEz, sub_self]

end SectionConjecture.Standard
