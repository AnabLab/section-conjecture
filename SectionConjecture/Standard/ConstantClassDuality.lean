import Mathlib.Algebra.Category.Grp.Injective
import SectionConjecture.Standard.ConstantClassLocal
import SectionConjecture.Standard.PeriodObstruction

/-!
# Cocycles of functions that are trivial at every point come from constants

Let `X` be a smooth projective curve over a finite extension `k` of `ℚ_p`, `L` the function field of
`X_{K̄}` and `G = Gal(K̄/k)`. Let `f : G × G → Lˣ` be a locally constant cochain that is trivial at
every point of `X_{K̄}` (`IsTrivialAt`). Then `f = c · ∂ψ` for locally constant `c : G × G → K̄ˣ`
and `ψ : G → Lˣ` (`exists_eq_constL_mul_funCob`). This is the step of the proof of S. Lichtenbaum,
*Duality theorems for curves over p-adic fields*, Invent. Math. 7 (1969), §5, Theorem 4, that uses
Tate's duality for the Jacobian (J. S. Milne, *Arithmetic Duality Theorems*, Corollary I.3.4).

Proof. The divisor of `f` is the coboundary of a cochain `D_σ` of divisors of degree zero
(`exists_divisor_cochain`). The class of `[D_σ]` in `H¹(G, Pic⁰(X_{K̄}))` is torsion, so for some
`Y` the classes `a_σ = [D_σ - (σ Y - Y)]` are killed by some `n > 0`. One can take `n` to be a
multiple of the degree of an invariant divisor; then there is a divisor `D₁` of degree one such that
the class of `n D₁` is invariant. Let `s_σ = [σ E - E]` be a Kummer cocycle, for a divisor `E` of
degree zero such that the class of `n E` is invariant. The cup product of `[σ D₁ - D₁]` and `s` is
the Brauer obstruction of `n E` (`IsObstruction.isUnitCoboundary_cup`). If it vanishes, the class of
`n E` contains an invariant divisor `E'`, and the cup product of `a` and `s` is the value of `f` at
`E'` (`isUnitCoboundary_eval_div_cup`), which is zero (`isUnitCoboundary_eval_of_invariant`). So, as
characters of the group of Kummer cocycles with values in `(1/n)ℤ/ℤ`, the cup product with `a` is a
multiple `m` of the cup product with `[σ D₁ - D₁]`. By local duality `a_σ - m [σ D₁ - D₁]` is a
Kummer cocycle `[σ E - E]`. Hence `D_σ - (σ Z - Z)` is principal for `Z = Y + m D₁ + E`.
-/

noncomputable section

namespace SectionConjecture.Standard

open TauCeti.AlgebraicGeometry AbelKummer ConstantExtension
open TauCeti.Divisor (principal degree eval IsUnitAtSupport)
open scoped TensorProduct

/-! ### Two facts on groups -/

/-- The class of a locally constant one-cocycle of a compact group is torsion. -/
theorem exists_nsmul_eq_smul_sub {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [AddCommGroup A] [DistribMulAction G A] {a : G → A}
    (ha : IsLocallyConstant a) (hac : ∀ σ τ, a (σ * τ) = a σ + σ • a τ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ z : A, ∀ σ, N • a σ = σ • z - z := by
  classical
  have h1 : a 1 = 0 := by simpa using hac 1 1
  let U : Subgroup G :=
    { carrier := {σ | a σ = 0}
      one_mem' := h1
      mul_mem' := fun {σ τ} hσ hτ ↦ by
        change a (σ * τ) = 0
        rw [hac, show a σ = 0 from hσ, show a τ = 0 from hτ, smul_zero, add_zero]
      inv_mem' := fun {σ} hσ ↦ by
        change a σ⁻¹ = 0
        have h2 := hac σ⁻¹ σ
        rwa [inv_mul_cancel, h1, show a σ = 0 from hσ, smul_zero, add_zero, eq_comm] at h2 }
  have hU : IsOpen (U : Set G) := ha.isOpen_fiber 0
  have : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hU
  have := Fintype.ofFinite (G ⧸ U)
  let b : G ⧸ U → A := Quotient.lift a fun σ τ hστ ↦ by
    have h2 : a (σ⁻¹ * τ) = 0 := QuotientGroup.leftRel_apply.mp hστ
    have h3 := hac σ (σ⁻¹ * τ)
    rw [mul_inv_cancel_left, h2, smul_zero, add_zero] at h3
    exact h3.symm
  have hb (σ : G) (q : G ⧸ U) : σ • b q = b (σ • q) - a σ := by
    induction q using QuotientGroup.induction_on with
    | H τ =>
      change σ • a τ = a (σ * τ) - a σ
      rw [hac, add_sub_cancel_left]
  refine ⟨Fintype.card (G ⧸ U), Fintype.card_ne_zero, -∑ q, b q, fun σ ↦ ?_⟩
  rw [smul_neg, Finset.smul_sum, Finset.sum_congr rfl fun q _ ↦ hb σ q, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.sum_equiv (MulAction.toPerm σ) (fun q ↦ b (σ • q)) b
      fun q ↦ rfl]
  abel

/-- If the kernel of a character `χ` with values in `(1/n)ℤ/ℤ` contains that of another one, then
`χ` is an integral multiple of the latter. -/
theorem exists_eq_zsmul_of_ker_le {S : Type*} [AddCommGroup S] {n : ℕ} (hn : n ≠ 0)
    (χ θ : S →+ AddCircle (1 : ℚ)) (hθ : ∀ s, n • θ s = 0)
    (h : ∀ s, θ s = 0 → χ s = 0) : ∃ m : ℤ, ∀ s, χ s = m • θ s := by
  let u : AddCircle (1 : ℚ) := ((n : ℚ)⁻¹ : ℚ)
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hu (x : AddCircle (1 : ℚ)) (hx : n • x = 0) : ∃ m : ℤ, x = m • u := by
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℚ) (x := n • q)).mp hx
    refine ⟨m, ?_⟩
    change (q : AddCircle (1 : ℚ)) = ((m • (n : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ))
    congr 1
    rw [zsmul_one, nsmul_eq_mul] at hm
    rw [zsmul_eq_mul, hm, mul_comm (n : ℚ), mul_inv_cancel_right₀ hnQ]
  have hun : n • u = 0 := by
    change ((n • (n : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)) = 0
    rw [nsmul_eq_mul, mul_inv_cancel₀ hnQ]
    exact AddCircle.coe_period 1
  -- `χ` factors through `θ`
  obtain ⟨Θ, hΘ⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift θ) (QuotientAddGroup.kerLift_injective θ)
    (QuotientAddGroup.lift θ.ker χ fun s hs ↦ h s hs)
  have hΘ' (s : S) : Θ (θ s) = χ s :=
    DFunLike.congr_fun hΘ (QuotientAddGroup.mk s)
  obtain ⟨m, hm⟩ := hu (Θ u) (by rw [← map_nsmul, hun, map_zero])
  refine ⟨m, fun s ↦ ?_⟩
  obtain ⟨l, hl⟩ := hu (θ s) (hθ s)
  rw [← hΘ', hl, map_zsmul, hm, smul_comm]

/-! ### Cup products as elements of `ℚ/ℤ` -/

section Cup

variable {k Kb : Type} [Field k] [Field Kb] [Algebra k Kb] {M : Type} [AddCommGroup M]
  [DistribMulAction Gal(Kb/k) M] {n : ℕ} (e : M →+ M →+ Additive (rootsOfUnity n Kb))

/-- The cup product of two cocycles is a cocycle. -/
theorem unitCup_mem_unitCocycles (hM : ∀ x : M, IsLocallyConstant fun σ : Gal(Kb/k) ↦ σ • x)
    (he : ∀ (σ : Gal(Kb/k)) (x y : M),
      ((Additive.toMul (e (σ • x) (σ • y)) : rootsOfUnity n Kb) : Kbˣ) =
        unitsAct σ (Additive.toMul (e x y) : rootsOfUnity n Kb))
    {a b : Gal(Kb/k) → M} (ha : IsLocallyConstant a) (hac : ∀ σ τ, a (σ * τ) = a σ + σ • a τ)
    (hb : IsLocallyConstant b) (hbc : ∀ σ τ, b (σ * τ) = b σ + σ • b τ) :
    unitCup e a b ∈ unitCocycles k Kb := by
  refine ⟨((ha.comp_continuous continuous_fst).prodMk (isLocallyConstant_apply_snd hM hb)).comp
    fun p : M × M ↦ ((Additive.toMul (e p.1 p.2) : rootsOfUnity n Kb) : Kbˣ), fun σ τ ρ ↦ ?_⟩
  simp only [unitCup]
  rw [← he]
  refine congrArg (fun z : Additive (rootsOfUnity n Kb) ↦
    ((Additive.toMul z : rootsOfUnity n Kb) : Kbˣ)) (?_ : e (σ • a τ) (σ • τ • b ρ) +
      e (a σ) (σ • b (τ * ρ)) = e (a (σ * τ)) ((σ * τ) • b ρ) + e (a σ) (σ • b τ))
  rw [hbc, hac, smul_add, map_add, map_add, AddMonoidHom.add_apply, ← mul_smul]
  abel

end Cup

variable {k F Kb L : Type} [Field k] [Field F] [Algebra k F] [Field Kb] [Algebra k Kb]
  [Field L] [Algebra Kb L] [Algebra (Kb ⊗[k] F) L] [IsScalarTower Kb (Kb ⊗[k] F) L]
  [IsFractionRing (Kb ⊗[k] F) L]

/-! ### Kummer cocycles in the torsion of `Pic⁰` -/

section Kummer

variable {A : Type} [AddCommGroup A] [DistribMulAction Gal(Kb/k) A]

attribute [local instance] torsionByAction

variable (k Kb A) in
/-- The Kummer cocycles `σ ↦ σ x - x` in `A[n]`, for `x ∈ A` such that `n x` is invariant. -/
def kummerCocycles (n : ℕ) : AddSubgroup (Gal(Kb/k) → AddSubgroup.torsionBy A (n : ℤ)) where
  carrier := {s | ∃ x : A, (∀ σ : Gal(Kb/k), σ • n • x = n • x) ∧ ∀ σ, (s σ : A) = σ • x - x}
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
    abel

theorem isLocallyConstant_of_mem_kummerCocycles
    (hA : ∀ x : A, IsLocallyConstant fun σ : Gal(Kb/k) ↦ σ • x) {n : ℕ}
    {s : Gal(Kb/k) → AddSubgroup.torsionBy A (n : ℤ)} (hs : s ∈ kummerCocycles k Kb A n) :
    IsLocallyConstant s := by
  obtain ⟨x, hx, hs⟩ := hs
  refine IsLocallyConstant.desc _ (Subtype.val : _ → A) ?_ Subtype.val_injective
  rw [show (Subtype.val ∘ s : Gal(Kb/k) → A) = fun σ ↦ σ • x - x from funext hs]
  exact (hA x).comp (· - x)

theorem map_mul_of_mem_kummerCocycles {n : ℕ}
    {s : Gal(Kb/k) → AddSubgroup.torsionBy A (n : ℤ)} (hs : s ∈ kummerCocycles k Kb A n)
    (σ τ : Gal(Kb/k)) : s (σ * τ) = s σ + σ • s τ := by
  obtain ⟨x, hx, hs⟩ := hs
  refine Subtype.ext ?_
  change (s (σ * τ) : A) = (s σ : A) + σ • (s τ : A)
  rw [hs, hs, hs, smul_sub, mul_smul]
  abel

variable [IsAlgClosure k Kb] [CharZero k] {hL : TauCeti.IsFunctionField Kb L}

/-- `IsObstruction.isUnitCoboundary_cup` in terms of the Weil pairing on `A[n]`: the cup product of
`[σ D - D]` and `[σ E - E]` is `deg D` times the obstruction of the class of `n E`. -/
theorem isUnitCoboundary_div_unitCup [IsAlgClosed Kb] (hF : IsCurveFunctionField k F)
    (ab : AbelIso hL A)
    (hab : ∀ (σ : Gal(Kb/k)) (D : TauCeti.Divisor Kb L), degree D = 0 →
      abelSum ab.α (divAct F σ D) = σ • abelSum ab.α D)
    {n : ℕ} [NeZero (n : Kb)] {D E : TauCeti.Divisor Kb L} {r g : Gal(Kb/k) → Lˣ}
    {d c : Gal(Kb/k) × Gal(Kb/k) → Kbˣ}
    (hr : IsObstruction F hL ((n : ℤ) • D) r d) (hg : IsObstruction F hL ((n : ℤ) • E) g c)
    (hE : degree E = 0)
    (hdisj : ∀ σ τ : Gal(Kb/k), Disjoint (divAct F σ D).support (divAct F τ E).support)
    {a b : Gal(Kb/k) → AddSubgroup.torsionBy A (n : ℤ)}
    (ha : ∀ σ, (a σ : A) = abelSum ab.α (divAct F σ D - D))
    (hb : ∀ σ, (b σ : A) = σ • abelSum ab.α E - abelSum ab.α E) :
    IsUnitCoboundary fun p ↦ c p ^ degree D / unitCup (ab.weilPairing n) a b p := by
  classical
  have hdeg0 (σ : Gal(Kb/k)) (D : TauCeti.Divisor Kb L) : degree (divAct F σ D - D) = 0 := by
    rw [map_sub, degree_divAct, sub_self]
  have hone (B : TauCeti.Divisor Kb L) : divAct F (1 : Gal(Kb/k)) B = B :=
    (divAct F (1 : Gal(Kb/k))).injective (by rw [← divAct_mul, mul_one])
  have key (p : Gal(Kb/k) × Gal(Kb/k)) : unitCup (ab.weilPairing n) a b p =
      eval (divAct F p.1 (divAct F p.2 E - E)) (r p.1) /
        eval (divAct F p.1 D - D) (funAct F p.1 (g p.2)) := by
    obtain ⟨σ, τ⟩ := p
    have hadm : WeilPairing.Admissible hL n (divAct F σ D - D)
        (divAct F σ (divAct F τ E - E)) (r σ) (funAct F σ (g τ)) := by
      refine ⟨hdeg0 _ _, by rw [degree_divAct, hdeg0], ?_, ?_, ?_⟩
      · rw [hr.principal_eq, map_zsmul, smul_sub]
      · rw [← divAct_principal F hL, hg.principal_eq, map_zsmul, ← smul_sub, map_zsmul]
      · rw [map_sub, ← divAct_mul]
        have h1 (ρ : Gal(Kb/k)) : Disjoint D.support (divAct F ρ E).support := by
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

/-- `isUnitCoboundary_eval_div_cup` in terms of the Weil pairing on `A[n]`: the cup product of
`[D_σ]` and `[σ E - E]` is the value of `f` at the invariant divisor `n E + div φ`. -/
theorem isUnitCoboundary_eval_div_unitCup [IsAlgClosed Kb] (hF : IsCurveFunctionField k F)
    (ab : AbelIso hL A)
    (hab : ∀ (σ : Gal(Kb/k)) (D : TauCeti.Divisor Kb L), degree D = 0 →
      abelSum ab.α (divAct F σ D) = σ • abelSum ab.α D)
    {n : ℕ} [NeZero (n : Kb)]
    {f : Gal(Kb/k) × Gal(Kb/k) → Lˣ} {D : Gal(Kb/k) → TauCeti.Divisor Kb L}
    (hDloc : IsLocallyConstant D) (hD0 : ∀ σ, degree (D σ) = 0)
    (hDf : ∀ σ τ, divAct F σ (D τ) - D (σ * τ) + D σ = principal hL (f (σ, τ)))
    {E : TauCeti.Divisor Kb L} (hE : degree E = 0) {φ : Lˣ}
    (hinv : ∀ σ : Gal(Kb/k), divAct F σ ((n : ℤ) • E + principal hL φ) =
      (n : ℤ) • E + principal hL φ)
    (hdE : ∀ σ τ : Gal(Kb/k), Disjoint (D σ).support (divAct F τ E).support)
    (hdφ : ∀ σ τ : Gal(Kb/k),
      Disjoint (D σ).support (principal hL (funAct F τ φ)).support)
    {a b : Gal(Kb/k) → AddSubgroup.torsionBy A (n : ℤ)}
    (ha : ∀ σ, (a σ : A) = abelSum ab.α (D σ))
    (hb : ∀ σ, (b σ : A) = σ • abelSum ab.α E - abelSum ab.α E) :
    IsUnitCoboundary fun p ↦ eval ((n : ℤ) • E + principal hL φ) (f p) /
      unitCup (ab.weilPairing n) a b p := by
  classical
  -- functions with divisors `n D_σ`
  have hn (B : TauCeti.Divisor Kb L) : ∃ r : Lˣ,
      degree B = 0 → n • abelSum ab.α B = 0 → principal hL r = (n : ℤ) • B := by
    by_cases h : degree B = 0 ∧ n • abelSum ab.α B = 0
    · obtain ⟨r, hr⟩ := ab.exists_principal ((n : ℤ) • B) (by rw [map_zsmul, h.1, smul_zero])
        (by rw [map_zsmul, natCast_zsmul, h.2])
      exact ⟨r, fun _ _ ↦ hr⟩
    · exact ⟨1, fun h1 h2 ↦ (h ⟨h1, h2⟩).elim⟩
  choose R hR using hn
  have hr (σ) : principal hL (R (D σ)) = (n : ℤ) • D σ := hR _ (hD0 σ) (by
    rw [← ha]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (a σ).2)
  have hgdiv (τ : Gal(Kb/k)) : principal hL (φ / funAct F τ φ) =
      (n : ℤ) • (divAct F τ E - E) := by
    rw [div_eq_mul_inv, TauCeti.Divisor.principal_mul, TauCeti.Divisor.principal_inv,
      ← divAct_principal F hL, smul_sub, ← map_zsmul]
    have h1 := hinv τ
    rw [map_add] at h1
    rw [← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add, add_comm, ← h1, add_comm]
  have key (p : Gal(Kb/k) × Gal(Kb/k)) : unitCup (ab.weilPairing n) a b p =
      eval (divAct F p.1 (divAct F p.2 E - E)) (R (D p.1)) /
        eval (D p.1) (funAct F p.1 (φ / funAct F p.2 φ)) := by
    obtain ⟨σ, τ⟩ := p
    have hdeg0 : degree (divAct F τ E - E) = 0 := by rw [map_sub, degree_divAct, sub_self]
    have hadm : WeilPairing.Admissible hL n (D σ)
        (divAct F σ (divAct F τ E - E)) (R (D σ)) (funAct F σ (φ / funAct F τ φ)) := by
      refine ⟨hD0 _, by rw [degree_divAct, hdeg0], hr σ, ?_, ?_⟩
      · rw [← divAct_principal F hL, hgdiv, map_zsmul]
      · rw [map_sub, ← divAct_mul]
        refine Disjoint.mono_right Finsupp.support_sub ?_
        rw [Finset.disjoint_union_right]
        exact ⟨hdE _ _, hdE _ _⟩
    refine WeilPairing.weilPairing_eq hadm ?_ ?_
    · apply ab.equiv.injective
      rw [ab.equiv_cls]
      exact (ha σ).symm.trans (ab.equiv.apply_symm_apply _).symm
    · apply ab.equiv.injective
      rw [ab.equiv_cls]
      refine Eq.trans ?_ (ab.equiv.apply_symm_apply _).symm
      change _ = σ • (b τ : A)
      rw [hb, hab σ _ hdeg0, map_sub, hab τ _ hE]
  simp only [key]
  exact isUnitCoboundary_eval_div_cup hF hDloc hDf (hDloc.comp R) hr hE hinv hdE hdφ

/-- **Local duality for the Jacobian, in terms of cocycles.** A cocycle in `A[n]` whose cup product
with every Kummer cocycle is a coboundary is a Kummer cocycle. This is
`mem_of_forall_isUnitCoboundary_cup` for the Kummer cocycles, which are isotropic by
`IsObstruction.isUnitCoboundary_cup`. -/
theorem mem_kummerCocycles_of_forall_isUnitCoboundary [IsAlgClosed Kb] (p : ℕ) [Fact p.Prime]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] (hF : IsCurveFunctionField k F)
    (ab : AbelIso hL A)
    (hab : ∀ (σ : Gal(Kb/k)) (D : TauCeti.Divisor Kb L), degree D = 0 →
      abelSum ab.α (divAct F σ D) = σ • abelSum ab.α D)
    (hA : ∀ x : A, IsLocallyConstant fun σ : Gal(Kb/k) ↦ σ • x)
    {n : ℕ} [NeZero n] [NeZero (n : Kb)] [Finite (AddSubgroup.torsionBy A (n : ℤ))]
    (hcard : Nat.card {x : FixedPoints.addSubgroup Gal(Kb/k) A // n • x = 0} ^ 2 *
        p ^ (Module.finrank ℚ_[p] k *
          padicValNat p (Nat.card (AddSubgroup.torsionBy A (n : ℤ)))) ≤
      Nat.card (FixedPoints.addSubgroup Gal(Kb/k) A ⧸
        (nsmulAddMonoidHom (α := FixedPoints.addSubgroup Gal(Kb/k) A) n).range) ^ 2)
    {a : Gal(Kb/k) → AddSubgroup.torsionBy A (n : ℤ)} (ha : IsLocallyConstant a)
    (hac : ∀ σ τ, a (σ * τ) = a σ + σ • a τ)
    (h : ∀ s ∈ kummerCocycles k Kb A n, IsUnitCoboundary (unitCup (ab.weilPairing n) a s)) :
    a ∈ kummerCocycles k Kb A n := by
  classical
  let G := Gal(Kb/k)
  let M := AddSubgroup.torsionBy A (n : ℤ)
  let j : TauCeti.Divisor Kb L →+ A := abelSum ab.α
  have hn : n ≠ 0 := NeZero.ne n
  have hdiv (a : A) : ∃ b : A, n • b = a := by
    obtain ⟨y, hy⟩ := WeilPairing.exists_nsmul_eq hL hn (ab.equiv.symm a)
    exact ⟨ab.equiv y, by rw [← map_nsmul, hy, ab.equiv.apply_symm_apply]⟩
  have hkum (x : A) (hx : ∀ σ : G, σ • n • x = n • x) :
      ∃ s ∈ kummerCocycles k Kb A n, ∀ σ, (s σ : A) = σ • x - x :=
    ⟨fun σ ↦ ⟨σ • x - x, AddSubgroup.torsionBy.nsmul_iff.mpr (by
      rw [nsmul_sub, ← hx σ, smul_comm σ n x, sub_self])⟩, ⟨x, hx, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩
  let Q := FixedPoints.addSubgroup Gal(Kb/k) A
  have hι (q : Q ⧸ (nsmulAddMonoidHom (α := Q) n).range) :
      ∃ (y : Q) (x : A) (s : G → M), (QuotientAddGroup.mk y = q) ∧ n • x = y ∧
        s ∈ kummerCocycles k Kb A n ∧ ∀ σ, (s σ : A) = σ • x - x := by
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
  refine mem_of_forall_isUnitCoboundary_cup (k := k) (Kb := Kb) (M := M) ?_ (ab.weilPairing n) ?_
    p (ab.weilPairing_nondegenerate n) ?_ (kummerCocycles k Kb A n)
    (fun s hs ↦ ⟨isLocallyConstant_of_mem_kummerCocycles hA hs, map_mul_of_mem_kummerCocycles hs⟩)
    ?_ ?_ s hsS ?_ ?_ ha hac h
  · exact fun x ↦ IsLocallyConstant.desc _ (Subtype.val : M → A) (hA x) Subtype.val_injective
  · exact fun σ x y ↦ ab.weilPairing_transport n σ.toRingEquiv
      (extendConstants (E := F) (L := L) σ) (extendConstants_algebraMap_const σ)
      (DistribSMul.toAddMonoidHom A σ) (hab σ) x y
  · intro y h
    refine ab.weilPairing_nondegenerate n y fun x ↦ ?_
    have h1 := ab.weilPairing_self n (x + y)
    rwa [map_add, map_add, AddMonoidHom.add_apply, AddMonoidHom.add_apply,
      ab.weilPairing_self, ab.weilPairing_self, h x, zero_add, zero_add, add_zero] at h1
  · intro t
    refine ⟨t, fun σ ↦ ?_, fun σ ↦ rfl⟩
    rw [AddSubgroup.torsionBy.nsmul_iff.mp t.2, smul_zero]
  · rintro s₁ ⟨x₁, hx₁, hsx₁⟩ s₂ ⟨x₂, hx₂, hsx₂⟩
    obtain ⟨D, hD, hDx⟩ := ab.exists_abelSum x₁
    obtain ⟨E, hE, hEx, hdisj⟩ := exists_abelSum_eq_disjoint hF ab D x₂
    have hinvE (E : TauCeti.Divisor Kb L) (hE : degree E = 0)
        (h : ∀ σ : G, σ • n • abelSum ab.α E = n • abelSum ab.α E) :
        ∃ (g : G → Lˣ) (c : G × G → Kbˣ), IsObstruction F hL ((n : ℤ) • E) g c := by
      have h1 : degree ((n : ℤ) • E) = 0 := by rw [map_zsmul, hE, smul_zero]
      refine exists_isObstruction hF hL fun σ ↦ ab.exists_principal _
        (by rw [map_sub, degree_divAct, sub_self]) ?_
      rw [map_sub, hab σ _ h1, map_zsmul, natCast_zsmul, h, sub_self]
    obtain ⟨r, d, hr⟩ := hinvE D hD (by rwa [hDx])
    obtain ⟨g, c, hg⟩ := hinvE E hE (by rwa [hEx])
    have h1 := isUnitCoboundary_one.div (isUnitCoboundary_div_unitCup hF ab hab hr hg hE hdisj
      (a := s₁) (b := s₂) (fun σ ↦ by rw [hsx₁, map_sub, hab σ _ hD, hDx])
      fun σ ↦ by rw [hsx₂, hEx])
    rw [hD] at h1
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

/-- There is a Galois invariant divisor of positive degree on `X_{K̄}`, for instance the sum of the
conjugates of a point. -/
theorem exists_invariant_degree_pos (hF : IsCurveFunctionField k F)
    (hL : TauCeti.IsFunctionField Kb L) :
    ∃ (P : ℕ) (D : TauCeti.Divisor Kb L), P ≠ 0 ∧ degree D = P ∧
      ∀ σ : Gal(Kb/k), divAct F σ D = D := by
  classical
  have : IsAlgClosed Kb := IsAlgClosure.isAlgClosed k
  obtain ⟨R⟩ := TauCeti.Place.nonempty hL
  let s := (finite_range_placeAct hF hL R).toFinset
  have hs (Q) : Q ∈ s ↔ ∃ σ : Gal(Kb/k), placeAct F σ R = Q := by
    simp only [s, Set.Finite.mem_toFinset, Set.mem_range]
  let D : TauCeti.Divisor Kb L := ∑ Q ∈ s, Finsupp.single Q 1
  refine ⟨s.card, D, Finset.card_ne_zero_of_mem ((hs R).mpr ⟨1, placeAct_one R⟩), ?_, fun σ ↦ ?_⟩
  · have h1 (Q : TauCeti.Place Kb L) :
        degree (Finsupp.single Q 1 : TauCeti.Divisor Kb L) = 1 := by
      have := TauCeti.Divisor.degree_ofPoint Q
      rwa [WeilPairing.degree_place hL] at this
    simp only [D, map_sum, h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  · simp only [D, map_sum]
    refine Finset.sum_bijective (placeAct F σ) (placeAct F σ).bijective (fun Q ↦ ?_)
      fun Q _ ↦ transport_single _ _ _ Q 1
    rw [hs, hs]
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨σ * τ, placeAct_mul σ τ R⟩
    · rintro ⟨τ, h⟩
      refine ⟨σ⁻¹ * τ, ?_⟩
      rw [placeAct_mul, h, ← placeAct_mul, inv_mul_cancel, placeAct_one]

end Kummer

end SectionConjecture.Standard
