import SectionConjecture.Standard.AbelIso
import SectionConjecture.Standard.TateDuality
import SectionConjecture.Standard.TateRank
import SectionConjecture.Foundations.AbelJacobiSystem
import SectionConjecture.Foundations.AbVarBridge
import SectionConjecture.Standard.AbelJacobiTheorem

/-!
# The Weil pairing on `A[n]` and the Tate pairing on `T_pA`

Layers 2 and 3 of the Weil pairing (#700), in the form posted on #700. Layer 1 is the pairing
`e_n` on `Pic⁰(F)[n]` of a function field `F` over an algebraically closed field `k`
(`Standard/WeilPairing.lean`).

**Layer 2: Abel data** (`Standard/AbelIso.lean`). An `AbelIso hF A` is a map `α` from the places
of `F` to an abelian group `A` whose sums over degree-zero divisors identify `Pic⁰(F)` with `A`:
they kill the principal divisors (Abel), and on degree-zero divisors their kernel is the principal
divisors and they are onto `A` (Jacobi). From such data, `AbelIso.equiv : Pic⁰(F) ≃+ A`, and
`AbelIso.weilPairing` carries `e_n` to `A[n]`. It inherits compatibility in `n`, Galois
equivariance, and, as stated in layer 1, alternation and nondegeneracy.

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
* `AbelIso`, `AbelIso.equiv`, `AbelIso.weilPairing` (in `Standard/AbelIso.lean`);
* `GaloisAbelData`, `GaloisAbelData.tatePairing`;
* `exists_tatePairing`: a nondegenerate alternating pairing `T_p(𝒥.J) × T_p(𝒥.J) → ℤ_p(1)` for the
  Jacobian of a curve, from `nonempty_galoisAbelData`.
-/

open TauCeti TauCeti.Divisor SAV CategoryTheory
open SectionConjecture.WeilPairing SectionConjecture.AbelKummer

namespace SectionConjecture.Standard

noncomputable section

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

end TateModule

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
  (d.abel.weilPairing (p ^ m)).compr₂
    (PadicTateTwist.levelAddEquivRootsOfUnity (p := p) (K := Kb) m).symm.toAddMonoidHom

theorem levelPairing_apply (m : ℕ) (x y : TateModuleLevel p (A.Point Kb) m) :
    haveI := IsAlgClosure.isAlgClosed (R := K) (K := Kb)
    haveI := neZero_pow K (Kb := Kb) p m
    d.levelPairing p m x y = (PadicTateTwist.levelAddEquivRootsOfUnity m).symm
      (d.abel.weilPairing (p ^ m) x y) :=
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
  rw [PadicTateTwist.coe_levelAddEquivRootsOfUnity_symm,
    PadicTateTwist.coe_levelAddEquivRootsOfUnity_symm]
  refine congrArg Additive.ofMul ?_
  exact d.abel.weilPairing_mul_left (pow_succ' p m) x (p • y) _ _
    (tateModuleTransition_apply p _ m x) (by simp)

theorem levelPairing_map (σ : Gal(Kb/K)) (m : ℕ) (x y : TateModuleLevel p (A.Point Kb) m) :
    Additive.toMul (d.levelPairing p m (TateModule.levelMap (A.map σ.toAlgHom) m x)
        (TateModule.levelMap (A.map σ.toAlgHom) m y) : Additive Kbˣ) =
      Units.map (σ : Kb →* Kb) (Additive.toMul (d.levelPairing p m x y : Additive Kbˣ)) := by
  have := IsAlgClosure.isAlgClosed (R := K) (K := Kb)
  have := neZero_pow K (Kb := Kb) p m
  have hl (z : TateModuleLevel p (A.Point Kb) m) : TateModule.levelMap (A.map σ.toAlgHom) m z =
      torsionMap (A.map σ.toAlgHom) (p ^ m) z :=
    Subtype.ext (by rw [TateModule.levelMap_apply, coe_torsionMap])
  rw [hl, hl, levelPairing_apply, levelPairing_apply,
    PadicTateTwist.coe_levelAddEquivRootsOfUnity_symm,
    PadicTateTwist.coe_levelAddEquivRootsOfUnity_symm, toMul_ofMul, toMul_ofMul]
  exact d.abel.weilPairing_transport (p ^ m) σ.toRingEquiv (d.aut σ) (d.aut_algebraMap σ)
    (A.map σ.toAlgHom) (d.abelSum_transport σ) x y

omit [IsAlgClosure K Kb] [CharZero K] in
/-- The action on `ℤ_p(1)` is levelwise the action on roots of unity. -/
theorem proj_globalCycloRep_ρ (σ : Gal(Kb/K)) (z : globalCycloRep K Kb p) (m : ℕ) :
    ((Additive.toMul (TateModule.proj m ((globalCycloRep K Kb p).ρ σ z) : Additive Kbˣ) : Kbˣ) :
        Kb) =
      σ ((Additive.toMul (TateModule.proj m (z : PadicTateTwist p Kb) : Additive Kbˣ) : Kbˣ) :
        Kb) :=
  PadicTateTwist.coe_tateModuleProj_galoisRepresentation σ z m

/-- **The Tate pairing** `T_pA × T_pA → ℤ_p(1)` of Galois-equivariant Abel data: levelwise the Weil
pairing, `(x, y) ↦ (e_{p^m}(x_m, y_m))_m`. It is continuous, `ℤ_p`-bilinear and
`Gal(K̄/K)`-equivariant, nondegenerate (`tatePairing_nondegenerate`) and alternating
(`tatePairing_self`). -/
def tatePairing :
    TopPairing (globalTateRep A Kb p) (globalTateRep A Kb p) (globalCycloRep K Kb p) where
  bil := TateModule.tatePair (d.levelPairing p) (d.levelPairing_compat p)
  cont := TateModule.continuous_tatePair (d.levelPairing p) (d.levelPairing_compat p)
  equivariant σ x y := TateModule.ext fun m ↦ Subtype.ext <| Additive.toMul.injective <|
    Units.ext <| by
      rw [proj_globalCycloRep_ρ]
      exact congrArg Units.val (d.levelPairing_map p σ m _ _)

theorem proj_tatePairing (x y : globalTateRep A Kb p) (m : ℕ) :
    TateModule.proj m ((d.tatePairing p).bil x y : PadicTateTwist p Kb) =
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
  refine d.abel.weilPairing_nondegenerate (p ^ m) z fun y ↦
    (PadicTateTwist.levelAddEquivRootsOfUnity (p := p) (K := Kb) m).symm.injective ?_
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

/-- **Standard result.** Galois-equivariant Abel data for a Jacobian. For a coherent system of
Abel–Jacobi maps `𝒥` of a curve `X/K` and an algebraic closure `K̄`, the Jacobian `𝒥.J` has
Galois-equivariant Abel data. Take `L = K̄(X)`, the function field of `X_{K̄}`, with `Gal(K̄/K)`
acting through `K̄(X) = K(X) ⊗_K K̄`. Take `α` to be the Abel–Jacobi map `𝒥.abelJacobi K̄ y₀` at a
point `y₀ ∈ X(K̄)`, read on the places of `K̄(X)`, which are the points of `X(K̄)`.
* `(𝒥.J, AJ)` is the Albanese variety of `X_{K̄}`, so `𝒥.J ≅ Pic⁰(X_{K̄})` with `AJ(Q) = [Q − y₀]`
  (J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*, Springer, 1986, Proposition 6.1,
  with `f^P` defined in §2). The Abel sums of degree-zero divisors are their classes in
  `Pic⁰(X_{K̄}) = J(K̄)`: Abel's theorem and Jacobi inversion (Milne, §1–2).
* They are Galois-equivariant: `Pic⁰` and the Abel–Jacobi maps commute with base change
  (`abelJacobi_baseChange`). The base point drops out on degree-zero divisors
  (`abelJacobi_translate`).

In Lean, `L = Frac(K̄ ⊗_K K(X))` with `σ` acting as `σ ⊗ 1` (`extendConstants`), the places
read as points by `tensorCentre`, and Abel and Jacobi are `JacobianData.abel_jacobi`
(`Standard/AbelJacobiTheorem.lean`). Moving a place by `σ` moves its centre by `σ`
(`tensorCentre_transport`), which moves its Abel–Jacobi value by `σ` up to a constant
(`abelValue_specMap`). -/
theorem nonempty_galoisAbelData {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem) :
    Nonempty (GaloisAbelData (ofTC 𝒥.J) Kb) := by
  have := IsAlgClosure.isAlgClosed (R := K) (K := Kb)
  obtain ⟨E, _, _, ξ, hflat, hmono⟩ := X.exists_genericPoint
  have := X.isDomain_tensor ξ hflat hmono Kb
  let L := FractionRing (TensorProduct K Kb E)
  have hL : TauCeti.IsFunctionField Kb L := X.isFunctionField_tensor ξ hflat hmono Kb L
  obtain ⟨R₀⟩ := TauCeti.Place.nonempty hL
  let q₀ := ConstantExtension.tensorCentre ξ hL R₀
  let α := fun R : TauCeti.Place Kb L ↦ abelValue (ofTC 𝒥.J)
    (𝒥.abelJacobi Kb (X.rationalPointOfSpec q₀)) (AlgHom.id K Kb)
    (ConstantExtension.tensorCentre ξ hL R)
  obtain ⟨h₁, h₂, h₃⟩ :=
    𝒥.toJacobianData.abel_jacobi ξ hflat hmono hL (X.rationalPointOfSpec q₀)
  refine ⟨{
    L := L
    isFunctionField := hL
    abel := ⟨α, h₁, h₂, h₃⟩
    aut := fun σ ↦ ConstantExtension.extendConstants (E := E) (L := L) σ
    aut_algebraMap := fun σ c ↦ ConstantExtension.extendConstants_algebraMap_const σ c
    abelSum_transport := fun σ D hD ↦ ?_ }⟩
  have hα (R : TauCeti.Place Kb L) :
      α (TauCeti.Place.equivOfRingEquiv σ.toRingEquiv
        (ConstantExtension.extendConstants (E := E) (L := L) σ)
        (ConstantExtension.extendConstants_algebraMap_const σ) R) =
      (ofTC 𝒥.J).map σ.toAlgHom (α R) + abelValue (ofTC 𝒥.J)
        (𝒥.abelJacobi Kb (X.rationalPointOfSpec q₀)) (AlgHom.id K Kb)
        (SAV.specMap σ.toAlgHom ≫ q₀) :=
    (congrArg (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi Kb (X.rationalPointOfSpec q₀))
      (AlgHom.id K Kb)) (ConstantExtension.tensorCentre_transport ξ hL σ R)).trans
      (abelValue_specMap 𝒥 σ q₀ _)
  refine (abelSum_transport_add _ _ _
    (fun R ↦ R.degree_eq_one_of_isAlgClosed_of_isFunctionField hL) α _ _ hα D).trans ?_
  rw [hD, zero_smul, add_zero]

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
