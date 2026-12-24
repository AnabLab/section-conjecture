import SectionConjecture.Standard.WeilPairing
import SectionConjecture.Standard.TateDuality
import SectionConjecture.Standard.TateRank
import SectionConjecture.Foundations.AbelJacobiSystem
import SectionConjecture.Foundations.AbVarBridge

/-!
# The Weil pairing on `A[n]` and the Tate pairing on `T_pA`

Layers 2 and 3 of the Weil pairing (#700), in the form posted on #700. Layer 1 is the pairing
`e_n` on `Pic⁰(F)[n]` of a function field `F` over an algebraically closed field `k`
(`Standard/WeilPairing.lean`).

**Layer 2: Abel data.** An `AbelIso hF A` is a map `α` from the places of `F` to an abelian group
`A` whose sums over degree-zero divisors identify `Pic⁰(F)` with `A`: they kill the principal
divisors (Abel), and on degree-zero divisors their kernel is the principal divisors and they are
onto `A` (Jacobi). From such data, `AbelIso.equiv : Pic⁰(F) ≃+ A`, and `AbelIso.weilPairing`
carries `e_n` to `A[n]`. It inherits compatibility in `n`, Galois equivariance, and, as stated in
layer 1, alternation and nondegeneracy.

**Layer 3: the Tate pairing.** For an abelian variety `A` over `K` and an algebraic closure `K̄`, a
`GaloisAbelData A K̄` is Abel data for `A(K̄)` on a function field `L/K̄`, together with a
semilinear action of `Gal(K̄/K)` on `L` under which the Abel sums of degree-zero divisors are
equivariant. From any such data, `GaloisAbelData.tatePairing` is a continuous, `ℤ_p`-bilinear,
Galois-equivariant pairing `T_pA × T_pA → ℤ_p(1)` (TauCeti's `TopPairing`, with `ℤ_p(1)` the
`globalCycloRep` of `Standard/TateDuality.lean`), defined levelwise by
`(x, y) ↦ (e_{p^m}(x_m, y_m))_m`. It is nondegenerate (`tatePairing_nondegenerate`) and
alternating (`tatePairing_self`). So it is a pairing of the kind that the duality statements of
`Standard/TateDuality.lean` and `Standard/PoitouTate.lean` take as their parameter.

**Standard result.** `nonempty_galoisAbelData`: for a coherent system of Abel–Jacobi maps `𝒥` of a
curve `X/K`, such data exists for the Jacobian `𝒥.J`. Take `L = K̄(X)` with `Gal(K̄/K)` acting on
the constants, and `α` the Abel–Jacobi map at a point `y₀ ∈ X(K̄)`, read on the places of `K̄(X)`.
It is a `Prop`, so no construction rests on it. The Galois condition is asked only on degree-zero
divisors: if `y₀` is not `K`-rational, `α` itself is equivariant only up to the translation by
`[σ y₀ - y₀]`.

## Main definitions

* `TateModule.tatePair`: the pairing of Tate modules given by compatible pairings of the levels;
* `AbelIso`, `AbelIso.equiv`, `AbelIso.weilPairing`;
* `GaloisAbelData`, `GaloisAbelData.tatePairing`;
* `exists_tatePairing`: a nondegenerate alternating pairing `T_p(𝒥.J) × T_p(𝒥.J) → ℤ_p(1)` for the
  Jacobian of a curve, from `nonempty_galoisAbelData`.
-/

open TauCeti TauCeti.Divisor SAV CategoryTheory
open SectionConjecture.WeilPairing SectionConjecture.AbelKummer

namespace SectionConjecture.Standard

noncomputable section

/-! ### Torsion -/

section Torsion

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- An additive map, restricted to the `n`-torsion. -/
def torsionMap (f : M →+ N) (n : ℕ) :
    AddSubgroup.torsionBy M (n : ℤ) →+ AddSubgroup.torsionBy N (n : ℤ) :=
  (f.comp (AddSubgroup.torsionBy M (n : ℤ)).subtype).codRestrict _ fun x ↦
    AddSubgroup.torsionBy.nsmul_iff.mpr (by
      change n • f (x : M) = 0
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero])

@[simp]
theorem coe_torsionMap (f : M →+ N) (n : ℕ) (x : AddSubgroup.torsionBy M (n : ℤ)) :
    (torsionMap f n x : N) = f x :=
  rfl

variable (k : Type*) [CommMonoid k]

/-- The `n`-th roots of unity, as the `n`-torsion of `kˣ` written additively. -/
def rootsToTorsion (n : ℕ) :
    Additive (rootsOfUnity n k) →+ AddSubgroup.torsionBy (Additive kˣ) (n : ℤ) :=
  (MonoidHom.toAdditive (rootsOfUnity n k).subtype).codRestrict _ fun ζ ↦
    AddSubgroup.torsionBy.nsmul_iff.mpr (by
      change Additive.ofMul (((Additive.toMul ζ : rootsOfUnity n k) : kˣ) ^ n) = 0
      rw [(mem_rootsOfUnity _ _).mp (Additive.toMul ζ).2]
      rfl)

variable {k}

@[simp]
theorem coe_rootsToTorsion (n : ℕ) (ζ : Additive (rootsOfUnity n k)) :
    Additive.toMul (rootsToTorsion k n ζ : Additive kˣ) = (Additive.toMul ζ : rootsOfUnity n k) :=
  rfl

theorem rootsToTorsion_injective (n : ℕ) : Function.Injective (rootsToTorsion k n) := by
  intro ζ ξ h
  have h' := congrArg (fun z : AddSubgroup.torsionBy (Additive kˣ) (n : ℤ) ↦
    Additive.toMul (z : Additive kˣ)) h
  exact Additive.toMul.injective (Subtype.ext h')

/-- `p^m ≠ 0` in an algebra over a field of characteristic zero. -/
theorem neZero_pow (K : Type*) {Kb : Type*} [Field K] [CharZero K] [Field Kb] [Algebra K Kb]
    (p : ℕ) [Fact p.Prime] (m : ℕ) : NeZero ((p ^ m : ℕ) : Kb) :=
  have := charZero_of_injective_algebraMap (algebraMap K Kb).injective
  ⟨Nat.cast_ne_zero.mpr (pow_ne_zero m (Fact.out : p.Prime).ne_zero)⟩

end Torsion

/-! ### Pairings of Tate modules -/

namespace TateModule

variable {p : ℕ} [Fact p.Prime] {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C]
  (e : ∀ m, TateModuleLevel p A m →+ TateModuleLevel p B m →+ TateModuleLevel p C m)
  (he : ∀ m x y, tateModuleTransition p C m (e (m + 1) x y) =
    e m (tateModuleTransition p A m x) (tateModuleTransition p B m y))

omit [Fact p.Prime] in
theorem level_smul_left (m : ℕ) (z : ZMod (p ^ m)) (x : TateModuleLevel p A m)
    (y : TateModuleLevel p B m) : e m (z • x) y = z • e m x y :=
  ZMod.map_smul ((e m).flip y) z x

omit [Fact p.Prime] in
theorem level_smul_right (m : ℕ) (z : ZMod (p ^ m)) (x : TateModuleLevel p A m)
    (y : TateModuleLevel p B m) : e m x (z • y) = z • e m x y :=
  ZMod.map_smul (e m x) z y

/-- **The pairing of Tate modules** given by pairings `e m` of the levels that are compatible with
the transition maps: `(x, y) ↦ (e m (x_m, y_m))_m`. -/
def tatePair : TateModule p A →ₗ[ℤ_[p]] TateModule p B →ₗ[ℤ_[p]] TateModule p C :=
  LinearMap.mk₂ ℤ_[p]
    (fun x y ↦ TateModule.mk (fun m ↦ e m (TateModule.proj m x) (TateModule.proj m y))
      fun m ↦ by rw [he, TateModule.proj_succ, TateModule.proj_succ])
    (fun x₁ x₂ y ↦ TateModule.ext fun m ↦ by
      simp only [TateModule.proj_mk, map_add, AddMonoidHom.add_apply])
    (fun c x y ↦ TateModule.ext fun m ↦ by
      simp only [TateModule.proj_mk, TateModule.proj_smul, level_smul_left])
    (fun x y₁ y₂ ↦ TateModule.ext fun m ↦ by simp only [TateModule.proj_mk, map_add])
    (fun c x y ↦ TateModule.ext fun m ↦ by
      simp only [TateModule.proj_mk, TateModule.proj_smul, level_smul_right])

@[simp]
theorem proj_tatePair (x : TateModule p A) (y : TateModule p B) (m : ℕ) :
    TateModule.proj m (tatePair e he x y) = e m (TateModule.proj m x) (TateModule.proj m y) :=
  rfl

/-- The pairing of Tate modules is jointly continuous. -/
theorem continuous_tatePair :
    Continuous fun q : TateModule p A × TateModule p B ↦ tatePair e he q.1 q.2 := by
  refine TateModule.continuous_iff.2 fun n ↦ (IsLocallyConstant.iff_eventually_eq _).2 fun q₀ ↦ ?_
  have h₁ := (continuous_fst.tendsto q₀).eventually ((IsLocallyConstant.iff_eventually_eq _).1
    (TateModule.isLocallyConstant_proj (p := p) (A := A) n) q₀.1)
  have h₂ := (continuous_snd.tendsto q₀).eventually ((IsLocallyConstant.iff_eventually_eq _).1
    (TateModule.isLocallyConstant_proj (p := p) (A := B) n) q₀.2)
  filter_upwards [h₁, h₂] with q hq₁ hq₂
  rw [proj_tatePair, proj_tatePair, hq₁, hq₂]

/-- If the levels of `B` are the projections of `T_pB` and each `e m` is nondegenerate on the left,
then so is the pairing of Tate modules. -/
theorem eq_zero_of_forall_tatePair_eq_zero
    (hsurj : ∀ m, Function.Surjective (TateModule.proj (p := p) (A := B) m))
    (hnd : ∀ m x, (∀ y, e m x y = 0) → x = 0) (x : TateModule p A)
    (h : ∀ y, tatePair e he x y = 0) : x = 0 :=
  TateModule.ext fun m ↦ by
    rw [map_zero]
    refine hnd m _ fun y ↦ ?_
    obtain ⟨y, rfl⟩ := hsurj m y
    rw [← proj_tatePair e he, h, map_zero]

/-- Alternating level pairings give an alternating pairing of Tate modules. -/
theorem tatePair_self {e : ∀ m, TateModuleLevel p A m →+ TateModuleLevel p A m →+
      TateModuleLevel p C m} (he : ∀ m x y, tateModuleTransition p C m (e (m + 1) x y) =
      e m (tateModuleTransition p A m x) (tateModuleTransition p A m y))
    (hself : ∀ m x, e m x x = 0) (x : TateModule p A) : tatePair e he x x = 0 :=
  TateModule.ext fun m ↦ by rw [proj_tatePair, hself, map_zero]

/-- Level pairings that intertwine additive maps `f, g, h` give a pairing of Tate modules that
intertwines the induced maps. -/
theorem tatePair_map (f : A →+ A) (g : B →+ B) (h : C →+ C)
    (hfgh : ∀ m x y, e m (TateModule.levelMap f m x) (TateModule.levelMap g m y) =
      TateModule.levelMap h m (e m x y))
    (x : TateModule p A) (y : TateModule p B) :
    tatePair e he (TateModule.map f x) (TateModule.map g y) =
      TateModule.map h (tatePair e he x y) :=
  TateModule.ext fun m ↦ by
    rw [proj_tatePair, TateModule.proj_map, TateModule.proj_map, TateModule.proj_map,
      proj_tatePair, hfgh]

end TateModule

/-! ### Layer 2: Abel data -/

section Abel

variable {k F : Type} [Field k] [Field F] [Algebra k F]

/-- **Abel data** for a function field `F/k` with values in an abelian group `A`: a map `α` from
the places of `F` to `A` whose sums over degree-zero divisors identify `Pic⁰(F)` with `A`. They
vanish on principal divisors (Abel's theorem); on degree-zero divisors their kernel consists of the
principal divisors, and they are onto `A` (Jacobi inversion). For `F = K̄(X)` and `A` the
`K̄`-points of the Jacobian, the Abel–Jacobi map at any point is one. -/
structure AbelIso (hF : IsFunctionField k F) (A : Type*) [AddCommGroup A] where
  /-- The Abel map on places. -/
  α : TauCeti.Place k F → A
  /-- Abel: principal divisors have Abel sum zero. -/
  abelSum_principal (f : Fˣ) : abelSum α (principal hF f) = 0
  /-- Jacobi, injectivity: a degree-zero divisor with Abel sum zero is principal. -/
  exists_principal (D : TauCeti.Divisor k F) (hD : degree D = 0) (h : abelSum α D = 0) :
    ∃ f : Fˣ, principal hF f = D
  /-- Jacobi, surjectivity: every element is the Abel sum of a degree-zero divisor. -/
  exists_abelSum (a : A) : ∃ D : TauCeti.Divisor k F, degree D = 0 ∧ abelSum α D = a

namespace AbelIso

variable {hF : IsFunctionField k F} {A : Type*} [AddCommGroup A] (ab : AbelIso hF A)

/-- The Abel sum on degree-zero divisors. -/
def degreeZeroSum : (degree (k := k) (F := F)).ker →+ A :=
  (abelSum ab.α).comp (degree (k := k) (F := F)).ker.subtype

theorem ker_le_ker_degreeZeroSum : (degreeZeroClassHom hF).ker ≤ ab.degreeZeroSum.ker :=
  fun D hD ↦ by
    obtain ⟨f, hf⟩ := (degreeZeroClassHom_eq_zero_iff hF).1 hD
    change abelSum ab.α D = 0
    rw [← hf, ab.abelSum_principal]

/-- The map `Pic⁰(F) → A` induced by the Abel sums. -/
def picHom : Pic0 hF →+ A :=
  (degreeZeroClassHom hF).liftOfSurjective (degreeZeroClassHom_surjective hF)
    ⟨ab.degreeZeroSum, ab.ker_le_ker_degreeZeroSum⟩

theorem picHom_cls (D : TauCeti.Divisor k F) (hD : degree D = 0) :
    ab.picHom (cls hF D hD) = abelSum ab.α D :=
  (degreeZeroClassHom hF).liftOfRightInverse_comp_apply _ _ _ ⟨D, hD⟩

theorem picHom_bijective : Function.Bijective ab.picHom := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨D, hD, rfl, -⟩ := exists_cls_eq x ∅
    rw [picHom_cls] at hx
    obtain ⟨f, hf⟩ := ab.exists_principal D hD hx
    exact (degreeZeroClassHom_eq_zero_iff hF).2 ⟨f, hf⟩
  · obtain ⟨D, hD, rfl⟩ := ab.exists_abelSum a
    exact ⟨cls hF D hD, ab.picHom_cls D hD⟩

/-- **The identification `Pic⁰(F) ≅ A`** given by Abel data. -/
def equiv : Pic0 hF ≃+ A :=
  AddEquiv.ofBijective ab.picHom ab.picHom_bijective

theorem equiv_cls (D : TauCeti.Divisor k F) (hD : degree D = 0) :
    ab.equiv (cls hF D hD) = abelSum ab.α D :=
  ab.picHom_cls D hD

/-- Under a semilinear automorphism `(σ, τ)` of `k ⊆ F` and an additive map `s` of `A` such that
the Abel sums of degree-zero divisors are equivariant, the identification `Pic⁰(F) ≅ A` is
equivariant. -/
theorem equiv_transport (σ : k ≃+* k) (τ : F ≃+* F)
    (hστ : ∀ c, τ (algebraMap k F c) = algebraMap k F (σ c)) (s : A →+ A)
    (hs : ∀ D, degree D = 0 → abelSum ab.α (transport σ τ hστ D) = s (abelSum ab.α D))
    (D : TauCeti.Divisor k F) (hD : degree D = 0) :
    ab.equiv (cls hF (transport σ τ hστ D) (by rwa [degree_transport])) =
      s (ab.equiv (cls hF D hD)) := by
  rw [equiv_cls, equiv_cls, hs D hD]

variable [IsAlgClosed k]

/-- **The Weil pairing on `A[n]`**, carried from `Pic⁰(F)[n]` along `AbelIso.equiv`. -/
def weilPairing (n : ℕ) [NeZero (n : k)] :
    AddSubgroup.torsionBy A (n : ℤ) →+ AddSubgroup.torsionBy A (n : ℤ) →+
      Additive (rootsOfUnity n k) :=
  ((WeilPairing.weilPairing hF n).comp (torsionMap ab.equiv.symm.toAddMonoidHom n)).compl₂
    (torsionMap ab.equiv.symm.toAddMonoidHom n)

theorem weilPairing_apply (n : ℕ) [NeZero (n : k)] (x y : AddSubgroup.torsionBy A (n : ℤ)) :
    ab.weilPairing n x y = WeilPairing.weilPairing hF n
      (torsionMap ab.equiv.symm.toAddMonoidHom n x)
      (torsionMap ab.equiv.symm.toAddMonoidHom n y) :=
  rfl

/-- The Weil pairing on `A[n]` is alternating (from `WeilPairing.weilPairing_self`). -/
theorem weilPairing_self (n : ℕ) [NeZero (n : k)] (x : AddSubgroup.torsionBy A (n : ℤ)) :
    ab.weilPairing n x x = 0 :=
  WeilPairing.weilPairing_self _

/-- The Weil pairing on `A[n]` is nondegenerate (from `WeilPairing.weilPairing_nondegenerate`). -/
theorem weilPairing_nondegenerate (n : ℕ) [NeZero (n : k)] (x : AddSubgroup.torsionBy A (n : ℤ))
    (h : ∀ y, ab.weilPairing n x y = 0) : x = 0 := by
  have h0 := WeilPairing.weilPairing_nondegenerate (torsionMap ab.equiv.symm.toAddMonoidHom n x)
    fun y ↦ by
      have := h (torsionMap ab.equiv.toAddMonoidHom n y)
      rwa [weilPairing_apply, show torsionMap ab.equiv.symm.toAddMonoidHom n
        (torsionMap ab.equiv.toAddMonoidHom n y) = y from
          Subtype.ext (ab.equiv.symm_apply_apply _)] at this
  exact Subtype.ext (ab.equiv.symm.map_eq_zero_iff.mp (congrArg Subtype.val h0))

/-- **Compatibility in `n`**: for `N = m n`, `x ∈ A[N]` and `y ∈ A[n]`, `e_N(x, y) = e_n(m x, y)`
(from `WeilPairing.weilPairing_mul_left`). -/
theorem weilPairing_mul_left {m n N : ℕ} (hN : N = m * n) [NeZero (N : k)] [NeZero (n : k)]
    (x y' : AddSubgroup.torsionBy A (N : ℤ)) (x' y : AddSubgroup.torsionBy A (n : ℤ))
    (hx : (x' : A) = m • (x : A)) (hy : (y' : A) = y) :
    ((Additive.toMul (ab.weilPairing N x y') : rootsOfUnity N k) : kˣ) =
      ((Additive.toMul (ab.weilPairing n x' y) : rootsOfUnity n k) : kˣ) := by
  subst hN
  have key := WeilPairing.weilPairing_mul_left m (torsionMap ab.equiv.symm.toAddMonoidHom (m * n) x)
    (torsionMap ab.equiv.symm.toAddMonoidHom n y)
  have e₁ : (torsionMap ab.equiv.symm.toAddMonoidHom (m * n) y' : Pic0 hF) =
      torsionMap ab.equiv.symm.toAddMonoidHom n y := by
    simp only [coe_torsionMap, hy]
  have e₂ : (torsionMap ab.equiv.symm.toAddMonoidHom n x' : Pic0 hF) =
      m • (torsionMap ab.equiv.symm.toAddMonoidHom (m * n) x : Pic0 hF) := by
    simp only [coe_torsionMap, hx, map_nsmul]
  rw [weilPairing_apply, weilPairing_apply,
    show torsionMap ab.equiv.symm.toAddMonoidHom (m * n) y' = ⟨_, by
      convert (torsionMap ab.equiv.symm.toAddMonoidHom (m * n) y').2 using 1
      exact e₁.symm⟩ from
      Subtype.ext e₁,
    show torsionMap ab.equiv.symm.toAddMonoidHom n x' = ⟨_, by
      convert (torsionMap ab.equiv.symm.toAddMonoidHom n x').2 using 1
      exact e₂.symm⟩ from
      Subtype.ext e₂]
  exact key

/-- **Galois equivariance**: under a semilinear automorphism `(σ, τ)` of `k ⊆ F` and an additive
map `s` of `A` with equivariant Abel sums on degree-zero divisors, `e_n(s x, s y) = σ (e_n(x, y))`
(from `WeilPairing.weilPairing_transport`). -/
theorem weilPairing_transport (n : ℕ) [NeZero (n : k)] (σ : k ≃+* k) (τ : F ≃+* F)
    (hστ : ∀ c, τ (algebraMap k F c) = algebraMap k F (σ c)) (s : A →+ A)
    (hs : ∀ D, degree D = 0 → abelSum ab.α (transport σ τ hστ D) = s (abelSum ab.α D))
    (x y : AddSubgroup.torsionBy A (n : ℤ)) :
    ((Additive.toMul (ab.weilPairing n (torsionMap s n x) (torsionMap s n y)) :
        rootsOfUnity n k) : kˣ) =
      Units.map (σ : k →* k) (Additive.toMul (ab.weilPairing n x y) : rootsOfUnity n k) := by
  obtain ⟨d⟩ := nonempty_datum (n := n)
    (AddSubgroup.torsionBy.nsmul_iff.mp (torsionMap ab.equiv.symm.toAddMonoidHom n x).2)
    (AddSubgroup.torsionBy.nsmul_iff.mp (torsionMap ab.equiv.symm.toAddMonoidHom n y).2)
  refine WeilPairing.weilPairing_transport σ τ hστ d.admissible d.cls_left d.cls_right ?_ ?_
  · simp only [coe_torsionMap, AddEquiv.coe_toAddMonoidHom]
    rw [AddEquiv.eq_symm_apply, ab.equiv_transport σ τ hστ s hs _ d.admissible.degree_left,
      d.cls_left]
    simp
  · simp only [coe_torsionMap, AddEquiv.coe_toAddMonoidHom]
    rw [AddEquiv.eq_symm_apply, ab.equiv_transport σ τ hστ s hs _ d.admissible.degree_right,
      d.cls_right]
    simp

end AbelIso

end Abel

/-! ### Layer 3: the Tate pairing -/

section Galois

variable {K : Type} [Field K] (A : AbVar K) (Kb : Type) [Field Kb] [Algebra K Kb]

/-- **Galois-equivariant Abel data** for an abelian variety `A/K` over an algebraic closure `K̄`:
a function field `L/K̄`, Abel data `abel : AbelIso _ A(K̄)` on it, and for each `σ ∈ Gal(K̄/K)` a
ring automorphism `aut σ` of `L` extending `σ` on the constants, under which the Abel sums of
degree-zero divisors are equivariant. For `A` the Jacobian of a curve `X/K`, take `L = K̄(X)` and
`α` an Abel–Jacobi map (`nonempty_galoisAbelData`). -/
structure GaloisAbelData where
  /-- The function field. -/
  L : Type
  [field : Field L]
  [algebra : Algebra Kb L]
  isFunctionField : IsFunctionField Kb L
  /-- The Abel data identifying `Pic⁰(L)` with `A(K̄)`. -/
  abel : AbelIso isFunctionField (A.Point Kb)
  /-- The action of `Gal(K̄/K)` on `L`. -/
  aut : Gal(Kb/K) → L ≃+* L
  aut_algebraMap (σ : Gal(Kb/K)) (c : Kb) :
    aut σ (algebraMap Kb L c) = algebraMap Kb L (σ.toRingEquiv c)
  /-- The Abel sums of degree-zero divisors are equivariant. -/
  abelSum_transport (σ : Gal(Kb/K)) (D : TauCeti.Divisor Kb L) (hD : degree D = 0) :
    abelSum abel.α (transport σ.toRingEquiv (aut σ) (aut_algebraMap σ) D) =
      A.map σ.toAlgHom (abelSum abel.α D)

attribute [instance] GaloisAbelData.field GaloisAbelData.algebra

namespace GaloisAbelData

variable {A Kb} [IsAlgClosure K Kb] [CharZero K] (d : GaloisAbelData A Kb) (p : ℕ) [Fact p.Prime]

/-- The Weil pairing `e_{p^m}` on `A(K̄)[p^m]`, with values in `K̄ˣ[p^m]`. -/
def levelPairing (m : ℕ) :
    TateModuleLevel p (A.Point Kb) m →+ TateModuleLevel p (A.Point Kb) m →+
      TateModuleLevel p (Additive Kbˣ) m :=
  haveI := IsAlgClosure.isAlgClosed (R := K) (K := Kb)
  haveI := neZero_pow K (Kb := Kb) p m
  (d.abel.weilPairing (p ^ m)).compr₂ (rootsToTorsion Kb (p ^ m))

theorem levelPairing_apply (m : ℕ) (x y : TateModuleLevel p (A.Point Kb) m) :
    haveI := IsAlgClosure.isAlgClosed (R := K) (K := Kb)
    haveI := neZero_pow K (Kb := Kb) p m
    d.levelPairing p m x y = rootsToTorsion Kb (p ^ m) (d.abel.weilPairing (p ^ m) x y) :=
  rfl

theorem levelPairing_compat (m : ℕ) (x y : TateModuleLevel p (A.Point Kb) (m + 1)) :
    tateModuleTransition p (Additive Kbˣ) m (d.levelPairing p (m + 1) x y) =
      d.levelPairing p m (tateModuleTransition p _ m x) (tateModuleTransition p _ m y) := by
  have := IsAlgClosure.isAlgClosed (R := K) (K := Kb)
  have := neZero_pow K (Kb := Kb) p m
  have := neZero_pow K (Kb := Kb) p (m + 1)
  apply Subtype.ext
  rw [tateModuleTransition_apply, ← AddSubgroup.coe_nsmul, ← map_nsmul, levelPairing_apply,
    levelPairing_apply]
  apply Additive.toMul.injective
  rw [coe_rootsToTorsion, coe_rootsToTorsion]
  exact d.abel.weilPairing_mul_left (pow_succ' p m) x (p • y) _ _
    (tateModuleTransition_apply p _ m x) (by simp)

theorem levelPairing_map (σ : Gal(Kb/K)) (m : ℕ) (x y : TateModuleLevel p (A.Point Kb) m) :
    d.levelPairing p m (TateModule.levelMap (A.map σ.toAlgHom) m x)
        (TateModule.levelMap (A.map σ.toAlgHom) m y) =
      TateModule.levelMap (unitsAct K Kb σ) m (d.levelPairing p m x y) := by
  have := IsAlgClosure.isAlgClosed (R := K) (K := Kb)
  have := neZero_pow K (Kb := Kb) p m
  have hl (z : TateModuleLevel p (A.Point Kb) m) : TateModule.levelMap (A.map σ.toAlgHom) m z =
      torsionMap (A.map σ.toAlgHom) (p ^ m) z :=
    Subtype.ext (by rw [TateModule.levelMap_apply, coe_torsionMap])
  apply Subtype.ext
  apply Additive.toMul.injective
  rw [TateModule.levelMap_apply, hl, hl, levelPairing_apply, levelPairing_apply,
    coe_rootsToTorsion]
  exact d.abel.weilPairing_transport (p ^ m) σ.toRingEquiv (d.aut σ) (d.aut_algebraMap σ)
    (A.map σ.toAlgHom) (d.abelSum_transport σ) x y

/-- **The Tate pairing** `T_pA × T_pA → ℤ_p(1)` of Galois-equivariant Abel data: levelwise the Weil
pairing, `(x, y) ↦ (e_{p^m}(x_m, y_m))_m`. It is continuous, `ℤ_p`-bilinear and
`Gal(K̄/K)`-equivariant, nondegenerate (`tatePairing_nondegenerate`) and alternating
(`tatePairing_self`). -/
def tatePairing :
    TopPairing (globalTateRep A Kb p) (globalTateRep A Kb p) (globalCycloRep K Kb p) where
  bil := TateModule.tatePair (d.levelPairing p) (d.levelPairing_compat p)
  cont := TateModule.continuous_tatePair (d.levelPairing p) (d.levelPairing_compat p)
  equivariant σ x y := TateModule.tatePair_map (d.levelPairing p) (d.levelPairing_compat p)
    (A.map σ.toAlgHom) (A.map σ.toAlgHom)
    (unitsAct K Kb σ) (d.levelPairing_map p σ) x y

theorem proj_tatePairing (x y : globalTateRep A Kb p) (m : ℕ) :
    TateModule.proj m ((d.tatePairing p).bil x y : CycloMod Kb p) =
      d.levelPairing p m (TateModule.proj m (x : TateModule p (A.Point Kb)))
        (TateModule.proj m (y : TateModule p (A.Point Kb))) :=
  rfl

/-- **The Tate pairing is nondegenerate**: from the nondegeneracy of the Weil pairing at every
level, since `A(K̄)[p^m]` has `p^{2gm}` points (`card_tateModuleLevel_eq`), so every point of it is
the `m`-th component of a point of `T_pA`. -/
theorem tatePairing_nondegenerate (x : globalTateRep A Kb p)
    (h : ∀ y, (d.tatePairing p).bil x y = 0) : x = 0 := by
  have := IsAlgClosure.isAlgClosed (R := K) (K := Kb)
  refine TateModule.eq_zero_of_forall_tatePair_eq_zero (d.levelPairing p) (d.levelPairing_compat p)
    (TateModule.proj_surjective
    (TateModule.tateModuleTransition_surjective_of_natCard (Fact.out : p.Prime).ne_zero
      (card_tateModuleLevel_eq A Kb p))) (fun m z hz ↦ ?_) x h
  have := neZero_pow K (Kb := Kb) p m
  refine d.abel.weilPairing_nondegenerate (p ^ m) z fun y ↦ rootsToTorsion_injective _ ?_
  rw [map_zero]
  exact hz y

/-- **The Tate pairing is alternating**, from `AbelIso.weilPairing_self`. -/
theorem tatePairing_self (x : globalTateRep A Kb p) : (d.tatePairing p).bil x x = 0 :=
  TateModule.tatePair_self (d.levelPairing_compat p) (fun m z ↦ by
    have := IsAlgClosure.isAlgClosed (R := K) (K := Kb)
    have := neZero_pow K (Kb := Kb) p m
    rw [levelPairing_apply, AbelIso.weilPairing_self, map_zero]) x

end GaloisAbelData

variable {A Kb} [IsAlgClosure K Kb]

/-- **Standard result: Galois-equivariant Abel data for a Jacobian.** For a coherent system of
Abel–Jacobi maps `𝒥` of a curve `X/K` and an algebraic closure `K̄`, the Jacobian `𝒥.J` has
Galois-equivariant Abel data. Take `L = K̄(X)`, the function field of `X_{K̄}`, with `Gal(K̄/K)`
acting through `K̄(X) = K(X) ⊗_K K̄`. Take `α` to be the Abel–Jacobi map `𝒥.abelJacobi K̄ y₀` at a
point `y₀ ∈ X(K̄)`, read on the places of `K̄(X)`, which are the points of `X(K̄)`.
* The Abel sums of degree-zero divisors are the classes `[D] ∈ Pic⁰(X_{K̄}) = J(K̄)`: Abel's theorem
  and Jacobi inversion (J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, Springer, 1986,
  §1–2).
* They are Galois-equivariant: `Pic⁰` and the Abel–Jacobi maps commute with base change
  (`abelJacobi_baseChange`). The base point drops out on degree-zero divisors.

The Lean inputs are `exists_abelJacobiSystem` (#664), `exists_geometric_abel_classes` and
`abelSum_classes`; what is missing is the identification of the places of `K̄(X)` with `X(K̄)`. -/
theorem nonempty_galoisAbelData {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) :
    Nonempty (GaloisAbelData (ofTC 𝒥.J) Kb) := by
  sorry

/-- **The Weil pairing on the Tate module of a Jacobian**: for a coherent system of Abel–Jacobi
maps `𝒥` of a curve over a field `K` of characteristic zero, `T_p(𝒥.J)` carries a continuous,
`ℤ_p`-bilinear, `Gal(K̄/K)`-equivariant pairing into `ℤ_p(1)` that is nondegenerate and
alternating: the `tatePairing` of the data of `nonempty_galoisAbelData`. -/
theorem exists_tatePairing [CharZero K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (p : ℕ) [Fact p.Prime] :
    ∃ e : TopPairing (globalTateRep (ofTC 𝒥.J) Kb p) (globalTateRep (ofTC 𝒥.J) Kb p)
        (globalCycloRep K Kb p),
      (∀ x, (∀ y, e.bil x y = 0) → x = 0) ∧ ∀ x, e.bil x x = 0 :=
  let ⟨d⟩ := nonempty_galoisAbelData (Kb := Kb) 𝒥
  ⟨d.tatePairing p, d.tatePairing_nondegenerate p, d.tatePairing_self p⟩

end Galois

end

end SectionConjecture.Standard
