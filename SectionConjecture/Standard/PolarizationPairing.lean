import SectionConjecture.Standard.PolarizationTranslation
import SectionConjecture.Standard.TateFormAlgClosed
import SectionConjecture.Standard.TateDuality

/-!
# The Weil pairing of a polarization on the Tate module

Let `A` be an abelian variety over a field `K` of characteristic zero and `L` a line bundle on `A`.
The commutator pairings `e_{p^k} : A[p^k] × A[p^k] → Ωˣ` of `L`
(`Standard/PolarizationTranslation.lean`) are compatible in `k` and give a `ℤ_p`-bilinear pairing
`tatePairing L Ω p : T_pA × T_pA → T_p(Ωˣ) = ℤ_p(1)`, for every field `Ω` over `K`. It is the
`p`-adic Weil pairing `(x, y) ↦ e_{p^∞}(x, λ_L y)` of the homomorphism `λ_L : A → A^∨`, up to sign
(D. Mumford, *Abelian Varieties*, §20 and §23).

* `tatePairing_map`: it commutes with `K`-embeddings `Ω → Ω'`, so it is Galois-equivariant;
* `exists_tatePairing_nondegenerate`: for some `L` (any ample one) it is nondegenerate, for every
  algebraically closed `Ω` and every prime `p`, whatever the degree of the polarization.
-/

open TauCeti SAV AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open SectionConjecture.LogBound.Vertical (base base_map model model_abVar points points_map
  points_symm)

namespace SectionConjecture.Standard

noncomputable section

section Limit

variable {p : ℕ} [Fact p.Prime] {P C : Type*} [AddCommGroup P] [AddCommGroup C]
  (w : ∀ k, TateModuleLevel p P k →+ TateModuleLevel p P k →+ C)
  (hw : ∀ k a b, p • w (k + 1) a b =
    w k (tateModuleTransition p P k a) (tateModuleTransition p P k b))

/-- Compatible pairings on the `p^k`-torsion give a pairing of Tate modules. -/
def limitPairing : TateModule p P →ₗ[ℤ_[p]] TateModule p P →ₗ[ℤ_[p]] TateModule p C :=
  LinearMap.mk₂ ℤ_[p]
    (fun x y ↦ TateModule.mk (fun k ↦ ⟨w k (TateModule.proj k x) (TateModule.proj k y), by
        apply AddSubgroup.torsionBy.nsmul_iff.mpr
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul, map_zero]⟩) fun k ↦ Subtype.ext (by
          rw [tateModuleTransition_apply, hw, TateModule.proj_succ, TateModule.proj_succ]))
    (fun x x' y ↦ TateModule.ext fun k ↦ Subtype.ext (by simp))
    (fun c x y ↦ TateModule.ext fun k ↦ Subtype.ext (by
      have h := ZMod.map_smul (((AddMonoidHom.flip (w k)) (TateModule.proj k y)).codRestrict
        (AddSubgroup.torsionBy C ((p ^ k : ℕ) : ℤ)) fun a ↦ by
          apply AddSubgroup.torsionBy.nsmul_iff.mpr
          rw [← map_nsmul, AddSubgroup.torsionBy.nsmul, map_zero])
        (PadicInt.toZModPow k c) (TateModule.proj k x)
      exact congrArg Subtype.val h))
    (fun x y y' ↦ TateModule.ext fun k ↦ Subtype.ext (by simp))
    (fun c x y ↦ TateModule.ext fun k ↦ Subtype.ext (by
      have h := ZMod.map_smul ((w k (TateModule.proj k x)).codRestrict
        (AddSubgroup.torsionBy C ((p ^ k : ℕ) : ℤ)) fun a ↦ by
          apply AddSubgroup.torsionBy.nsmul_iff.mpr
          rw [← map_nsmul, AddSubgroup.torsionBy.nsmul, map_zero])
        (PadicInt.toZModPow k c) (TateModule.proj k y)
      exact congrArg Subtype.val h))

theorem coe_proj_limitPairing (x y : TateModule p P) (k : ℕ) :
    (TateModule.proj k (limitPairing w hw x y) : C) =
      w k (TateModule.proj k x) (TateModule.proj k y) := rfl

/-- An element of a Tate module killed at all levels by `m ≠ 0` is zero. -/
theorem TateModule.eq_zero_of_forall_nsmul {m : ℕ} (hm : m ≠ 0) (x : TateModule p P)
    (h : ∀ k, m • (TateModule.proj k x : P) = 0) : x = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨j, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  refine TateModule.ext fun k ↦ Subtype.ext ?_
  have h1 : m' • (TateModule.proj k x : P) = 0 := by
    rw [TateModule.coe_proj_eq_pow_nsmul x k j, ← mul_nsmul', mul_comm]
    exact h (k + j)
  have h2 : p ^ k • (TateModule.proj k x : P) = 0 :=
    AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj k x).2
  have h3 := (Nat.Coprime.pow_right k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm').symm)
  rw [map_zero]
  exact AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes h3
    (addOrderOf_dvd_of_nsmul_eq_zero h1) (addOrderOf_dvd_of_nsmul_eq_zero h2))

omit [Fact p.Prime] in
/-- The projections of the Tate module of a `p`-divisible group are surjective. -/
theorem TateModule.proj_surjective_of_divisible (h : ∀ x : P, ∃ y, p • y = x) (k : ℕ) :
    Function.Surjective (TateModule.proj (p := p) (A := P) k) := by
  refine TateModule.proj_surjective (fun n x ↦ ?_) k
  obtain ⟨y, hy⟩ := h x
  exact ⟨⟨y, AddSubgroup.torsionBy.nsmul_iff.mpr (by
    rw [pow_succ, mul_nsmul', hy]
    exact AddSubgroup.torsionBy.nsmul_iff.mp x.2)⟩, Subtype.ext hy⟩

end Limit

section Weil

variable {K : Type} [Field K] {A : AbVar K} (L : (model A).alg.X.Line)

/-- The translation system of a line bundle on `A` over `Ω`. -/
abbrev thetaSystem (Ω : Type) [Field Ω] [Algebra K Ω] :=
  Theta.translationSystem (model_abVar A) L Ω

variable (Ω : Type) [Field Ω] [Algebra K Ω]

/-- **The commutator pairing `A[n] × A[n] → Ωˣ` of a line bundle on `A`** (written additively). -/
def pointWeil (n : ℕ) (a b : A.Point Ω) : Additive Ωˣ :=
  (thetaSystem L Ω).weil n (points A Ω a) (points A Ω b)

variable {Ω}

theorem nsmul_points {n : ℕ} {a : A.Point Ω} (h : n • a = 0) : n • points A Ω a = 0 := by
  rw [← map_nsmul, h, map_zero]

theorem pointWeil_map {Ω' : Type} [Field Ω'] [Algebra K Ω'] (φ : Ω →ₐ[K] Ω') {n : ℕ}
    {a b : A.Point Ω} (ha : n • a = 0) (hb : n • b = 0) :
    pointWeil L Ω' n (A.map φ a) (A.map φ b) = Theta.mapConst φ (pointWeil L Ω n a b) := by
  rw [pointWeil, points_map, points_map]
  exact Theta.weil_ptMap (model_abVar A) L φ (nsmul_points ha) (nsmul_points hb)

variable (Ω) (p : ℕ) [Fact p.Prime]

/-- The commutator pairing on the `p^k`-torsion, as a homomorphism. -/
def levelWeil (k : ℕ) :
    TateModuleLevel p (A.Point Ω) k →+ TateModuleLevel p (A.Point Ω) k →+ Additive Ωˣ :=
  (((thetaSystem L Ω).weilHom (p ^ k)).compl₂ (TateModule.levelMap (points A Ω).toAddMonoidHom k)
    ).comp (TateModule.levelMap (points A Ω).toAddMonoidHom k)

omit [Fact p.Prime] in
theorem levelWeil_apply (k : ℕ) (a b : TateModuleLevel p (A.Point Ω) k) :
    levelWeil L Ω p k a b = pointWeil L Ω (p ^ k) a b := rfl

omit [Fact p.Prime] in
theorem nsmul_levelWeil_succ (k : ℕ) (a b : TateModuleLevel p (A.Point Ω) (k + 1)) :
    p • levelWeil L Ω p (k + 1) a b = levelWeil L Ω p k
      (tateModuleTransition p _ k a) (tateModuleTransition p _ k b) := by
  have ha : (p * p ^ k) • points A Ω a = 0 := by
    rw [← pow_succ']
    exact nsmul_points (AddSubgroup.torsionBy.nsmul_iff.mp a.2)
  have hb := nsmul_points (AddSubgroup.torsionBy.nsmul_iff.mp (tateModuleTransition p _ k b).2)
  rw [← map_nsmul]
  change (thetaSystem L Ω).weil (p ^ (k + 1)) (points A Ω a) (points A Ω (p • (b : A.Point Ω))) =
    (thetaSystem L Ω).weil (p ^ k) (points A Ω (p • (a : A.Point Ω)))
      (points A Ω (p • (b : A.Point Ω)))
  rw [map_nsmul (points A Ω) p (a : A.Point Ω)]
  refine Eq.trans ?_ (TranslationSystem.weil_mul ha hb)
  congr 1
  exact pow_succ' p k

/-- **The Weil pairing `T_pA × T_pA → ℤ_p(1)` of a line bundle** on `A`, over `Ω`. -/
def tatePairing : TateModule p (A.Point Ω) →ₗ[ℤ_[p]] TateModule p (A.Point Ω) →ₗ[ℤ_[p]]
    PadicTateTwist p Ω :=
  limitPairing (levelWeil L Ω p) (nsmul_levelWeil_succ L Ω p)

variable {Ω p}

theorem coe_proj_tatePairing (x y : TateModule p (A.Point Ω)) (k : ℕ) :
    (TateModule.proj k (tatePairing L Ω p x y) : Additive Ωˣ) =
      pointWeil L Ω (p ^ k) (TateModule.proj k x) (TateModule.proj k y) := rfl

/-- The pairing commutes with embeddings of fields over `K`. -/
theorem tatePairing_map {Ω' : Type} [Field Ω'] [Algebra K Ω'] (φ : Ω →ₐ[K] Ω')
    (x y : TateModule p (A.Point Ω)) :
    tatePairing L Ω' p (TateModule.mapLinearMap (A.map φ) x)
        (TateModule.mapLinearMap (A.map φ) y) =
      TateModule.mapLinearMap (Units.map (φ : Ω →* Ω')).toAdditive (tatePairing L Ω p x y) :=
  TateModule.ext fun k ↦ Subtype.ext (pointWeil_map L φ
    (AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj k x).2)
    (AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj k y).2))

/-- **The Weil pairing of a polarization is nondegenerate on the Tate module**, for every prime `p`
and every algebraically closed field over `K` (D. Mumford, *Abelian Varieties*, §20 and §23). -/
theorem exists_tatePairing_nondegenerate [CharZero K] (A : AbVar K) :
    ∃ L : (model A).alg.X.Line, ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (p : ℕ)
      [Fact p.Prime] (x : TateModule p (A.Point Ω)), (∀ y, tatePairing L Ω p x y = 0) → x = 0 := by
  obtain ⟨L, m, hm, h⟩ := Theta.exists_kills_of_weil_eq_zero (model_abVar A)
  refine ⟨L, fun Ω _ _ _ p _ x hx ↦ TateModule.eq_zero_of_forall_nsmul hm x fun k ↦ ?_⟩
  have hp : p.Prime := Fact.out
  have hxk := nsmul_points (AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj k x).2)
  apply (points A Ω).injective
  rw [map_nsmul, map_zero]
  refine h Ω (p ^ k) (pow_ne_zero _ hp.ne_zero) (fun z ↦ ?_) _ hxk fun a ha ↦ ?_
  · obtain ⟨y, hy⟩ := PowAPI.surj A Ω (pow_pos hp.pos k) ((points A Ω).symm z)
    exact ⟨points A Ω y, by
      rw [← map_nsmul]
      exact (congrArg _ hy).trans (AddEquiv.apply_symm_apply _ _)⟩
  · obtain ⟨y, hy⟩ := TateModule.proj_surjective_of_divisible (PowAPI.surj A Ω hp.pos) k
      ⟨(points A Ω).symm a, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, ha, map_zero])⟩
    rw [TranslationSystem.weil_swap hxk ha, neg_eq_zero]
    have h1 := congrArg (fun z ↦ (TateModule.proj k z : Additive Ωˣ)) (hx y)
    rw [coe_proj_tatePairing, hy, pointWeil, AddEquiv.apply_symm_apply] at h1
    exact h1.trans (by rw [map_zero]; rfl)

end Weil

end

end SectionConjecture.Standard
