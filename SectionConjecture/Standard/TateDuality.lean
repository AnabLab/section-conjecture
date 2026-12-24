import SectionConjecture.Standard.KummerLocalization
import SectionConjecture.Standard.LocalInvariant
import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.LocalField

/-!
# Local Tate duality and global reciprocity for `V_pA` (statements)

The duality statements that the proof of Theorem 5.1 uses (item LD of the plan on #557, #706),
in the form posted on #706. They take the pairing on the Tate module as a parameter, so they do
not depend on the construction of the Weil pairing (#700).

**Coefficients.** `cycloRep L p` is `ℤ_p(1) = T_p(L̄ˣ)`, the Tate module of the units of an
algebraic closure, as a topological representation of `G_L` over `ℤ_p`: TauCeti's
`PadicTateTwist` with its Galois action. `globalCycloRep K Kb p` is the same over `Gal(K̄/K)`, and
`locCyclo ι n` localizes its cohomology along `ι : K̄ → L̄`, as `locTate` does for `T_pA`
(`Standard/KummerLocalization.lean`).

**Invariants.** For a nonarchimedean local field `L` of characteristic zero, the invariant of
`ℤ_p(1)`-classes at level `p^k` is `cycloInv L p k : H²(G_L, ℤ_p(1)) →+ ℚ/ℤ`: project to
`μ_{p^k}` and take the local invariant `inv` of `Standard/LocalInvariant.lean`. Since `inv` is
defined for representations over `ℤ`, the class is first read in the cohomology of the underlying
additive representation (TauCeti's `restrictScalarsIntEquiv`). Together the levels form the trace
`H²(G_L, ℤ_p(1)) ≅ ℤ_p`; that they detect classes is `eq_zero_of_forall_cycloInv_eq_zero`.

**The pairing.** A pairing `e : TopPairing T T ℤ_p(1)` on `T = T_pA` is a continuous,
`ℤ_p`-bilinear, Galois-equivariant map (TauCeti's `TopPairing`), and
`e.cup 1 1 : H¹(T) → H¹(T) → H²(ℤ_p(1))` is its cup product (TauCeti's `TopPairing.cup`). The
statements ask only that `e` be nondegenerate,
`∀ x, (∀ y, e x y = 0) → x = 0`, and not that it be perfect over `ℤ_p` or alternating: for an
isogeny factor such as `F_n` the polarization induced from `J_n` need not be principal, and its Weil
pairing is perfect only after `⊗ ℚ_p`. Rationally, a nondegenerate equivariant `e` is an
isomorphism `V ≅ V^*(1)`. The subspace `H¹_f` is functorial in `V` and is its own annihilator under
local duality (Bloch–Kato, Prop. 3.8), and for abelian varieties it is the Kummer image
(Bloch–Kato, Example 3.11). So the Kummer form holds for every such `e`, the Weil pairing of a
polarization being one of them. The statements are rational, written integrally "up to torsion":
at a finite level `p^n` the Kummer half would be false for a general pairing, since the Kummer
image of `A(L)/p^n` is not determined by the Galois module `A[p^n]`.

## Statements

Local, for an abelian variety `A` over `k` and a nonarchimedean local field `L ⊇ k` of
characteristic zero (of any residue characteristic):
* `subsingleton_tateRep_H0`, `exists_nsmul_eq_zero_tateRep_H2`, `finite_tateRep_H1`:
  `H⁰(G_L, T_pA) = 0`, `H²(G_L, T_pA)` is torsion and `H¹(G_L, T_pA)` is finitely generated; so
  `H⁰ = H² = 0` for `V_pA`.
* `exists_nsmul_eq_zero_of_forall_cup_eq_zero`: local Tate duality, as nondegeneracy of the cup
  product pairing on `H¹(G_L, V_pA)`.
* `cup_kummer_kummer` and `exists_nsmul_mem_kummerImage_of_forall_cup_kummer_eq_zero`: the Kummer
  image is its own annihilator up to torsion (fact 1 of the comment on #650).
* `eq_zero_of_forall_cycloInv_eq_zero`: the invariants at all levels detect classes in
  `H²(G_L, ℤ_p(1))`.

`EmbQp p σ` is `ℚ_p` as a `K`-algebra through an embedding `σ : K →+* ℚ_p`: when `p` splits
completely in `K`, these are the completions of `K` at the places over `p`.

Reciprocity against global points and Poitou–Tate duality in its self-annihilator form are in
`Standard/PoitouTate.lean`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §2 (local Tate duality) and §3
  (abelian varieties over local fields).
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (8.1.17)
  (the sum formula `0 → Br(k) → ⊕_v Br(k_v) → ℚ/ℤ → 0`, used in `Standard/PoitouTate.lean`).
* S. Bloch and K. Kato, *L-functions and Tamagawa numbers of motives*, The Grothendieck
  Festschrift I (1990), §3, Proposition 3.8 and Example 3.11.
* J.-P. Serre, *Local Fields*, Chapter XIII, §3 (`H²(G_L, μ_n) ≅ ℤ/n` by the invariant).
-/

open TauCeti SAV CategoryTheory Filter Topology ContCohomology

namespace SectionConjecture.Standard

noncomputable section

/-! ### `ℤ_p(1)` as a representation -/

section Cyclotomic

variable (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] (p : ℕ) [Fact p.Prime]

/-- The action of `σ ∈ Gal(Ω/K)` on `ℤ_p(1) = T_p(Ωˣ)` is continuous: it is induced by a map of
the torsion levels. -/
theorem continuous_galoisRepresentation_apply (σ : Ω ≃ₐ[K] Ω) :
    Continuous (PadicTateTwist.galoisRepresentation (p := p) (F := K) σ) :=
  TateModule.continuous_map _

/-- **`ℤ_p(1) = T_p(Ωˣ)` as a topological representation** of `Gal(Ω/K)` over `ℤ_p`: TauCeti's
`PadicTateTwist p Ω` with its Galois action `PadicTateTwist.galoisRepresentation`. For an algebraic
closure `Ω` of a field of characteristic zero the action is jointly continuous
(`PadicTateTwist.continuous_galoisRepresentation`). -/
def galCycloRep : TopRep ℤ_[p] (Ω ≃ₐ[K] Ω) :=
  TopRep.of (ContRepresentation.ofMonoidHom
    { toFun σ := ⟨PadicTateTwist.galoisRepresentation (p := p) (F := K) σ,
        continuous_galoisRepresentation_apply K Ω p σ⟩
      map_one' := ContinuousLinearMap.ext fun x ↦ by simp
      map_mul' σ τ := ContinuousLinearMap.ext fun x ↦ by simp [map_mul] })

end Cyclotomic

/-- **`ℤ_p(1)` over a field `L`**: the Tate module of `L̄ˣ` as a topological representation of
`G_L` over `ℤ_p`. -/
abbrev cycloRep (L : Type) [Field L] (p : ℕ) [Fact p.Prime] :
    TopRep ℤ_[p] (Field.absoluteGaloisGroup L) :=
  galCycloRep L (AlgebraicClosure L) p

/-- **`ℤ_p(1)` over `K`**, as a topological representation of `Gal(K̄/K)` for an algebraic closure
`K̄ = Kb`. -/
abbrev globalCycloRep (K : Type) [Field K] (Kb : Type) [Field Kb] [Algebra K Kb] (p : ℕ)
    [Fact p.Prime] : TopRep ℤ_[p] Gal(Kb/K) :=
  galCycloRep K Kb p

/-! ### Localization of `ℤ_p(1)`-classes -/

section Localization

variable {K : Type} [Field K] {Kb : Type} [Field Kb] [Algebra K Kb] [IsAlgClosure K Kb]
  {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra K L]

/-- **The comparison** `T_p(K̄ˣ) → T_p(L̄ˣ)` induced by `ι : K̄ → L̄`, a morphism of
representations of `G_L` when `Gal(K̄/K)` acts through the decomposition map of `ι`. -/
def cycloComparison (ι : Kb →ₐ[K] AlgebraicClosure L) :
    TopRep.res (decompHom ι : Field.absoluteGaloisGroup L →* Gal(Kb/K)) (globalCycloRep K Kb p) ⟶
      cycloRep L p :=
  TopRep.ofHom
    { toLinearMap := TateModule.mapLinearMap (Units.map (ι : Kb →* AlgebraicClosure L)).toAdditive
      cont := TateModule.continuous_map _
      isIntertwining' σ := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (Units.ext (decompHom_spec ι σ _)) }

/-- **Localization with `ℤ_p(1)` coefficients** `Hⁿ(Gal(K̄/K), ℤ_p(1)) ⟶ Hⁿ(G_L, ℤ_p(1))`:
restriction along the decomposition map of `ι`, followed by `cycloComparison ι`. -/
abbrev locCyclo (ι : Kb →ₐ[K] AlgebraicClosure L) (n : ℕ) :
    continuousCohomology n (globalCycloRep K Kb p) ⟶ continuousCohomology n (cycloRep L p) :=
  ContinuousCohomology.map (decompHom ι) (cycloComparison ι) n

end Localization

/-! ### Invariants of `ℤ_p(1)`-classes -/

section Invariant

variable (L : Type) [Field L] (p : ℕ) [Fact p.Prime]

/-- **The projection `ℤ_p(1) → μ_{p^k}`** (TauCeti's `PadicTateTwist.proj`), as a morphism of
representations of `G_L` over `ℤ` from the underlying additive representation of `ℤ_p(1)`. -/
def cycloToMu (k : ℕ) : TopRep.restrictScalarsInt.obj (cycloRep L p) ⟶ muRep L (p ^ k) :=
  TopRep.ofHom
    { toLinearMap := (PadicTateTwist.proj (p := p) (K := AlgebraicClosure L) k).toIntLinearMap
      cont := ((TateModule.isLocallyConstant_proj k).comp
        (PadicTateTwist.levelAddEquivRootsOfUnity k)).continuous
      isIntertwining' _ := ContinuousLinearMap.ext fun _ ↦ rfl }

variable [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]

/-- **The invariant at level `p^k`** of a class in `H²(G_L, ℤ_p(1))`, for a nonarchimedean local
field `L` of characteristic zero: the invariant `inv` of its image in `H²(G_L, μ_{p^k})`. It lies in
`p^{-k}ℤ/ℤ`, and the levels together are the trace `H²(G_L, ℤ_p(1)) → ℤ_p`. -/
def cycloInv (k : ℕ) : continuousCohomology 2 (cycloRep L p) →+ AddCircle (1 : ℚ) :=
  haveI : NeZero ((p ^ k : ℕ) : L) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero k (Fact.out : p.Prime).ne_zero)⟩
  AddMonoidHom.mk' (fun x ↦ inv L (p ^ k) (ContinuousCohomology.coeffMap (cycloToMu L p k) 2
      ((restrictScalarsIntEquiv (cycloRep L p) 2).symm x)))
    fun x y ↦ by simp [map_add, inv_add]

end Invariant

/-! ### Local Tate duality -/

section Local

variable {k : Type} [Field k] [CharZero k] (A : AbVar k) (L : Type) [Field L] [Algebra k L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]
  (p : ℕ) [Fact p.Prime]

/-- **Standard result.** `H⁰(G_L, T_pA) = 0`: the fixed points of `T_pA` are `T_p(A(L))`, which
vanishes because `A(L)` has finite `p`-power torsion: `A(L)` is a finite group times
`ℤ_ℓ^{g [L : ℚ_ℓ]}`, for `ℓ` the residue characteristic (A. Mattuck, *Abelian varieties over
`p`-adic ground fields*, Ann. of Math. 62 (1955), 92–119). No Lean proof: Mathlib, TauCeti and
openai/math have no local Tate duality and no local cohomology of abelian varieties. -/
theorem subsingleton_tateRep_H0 : Subsingleton (continuousCohomology 0 (tateRep A L p)) := by
  sorry

/-- **Standard result.** `H²(G_L, T_pA)` is torsion: it is finite, dual to the `p`-power torsion of
the dual abelian variety over `L` (Milne, *Arithmetic Duality Theorems*, I.2 and I.3). No Lean
proof: Mathlib, TauCeti and openai/math have no local Tate duality and no local cohomology of
abelian varieties. -/
theorem exists_nsmul_eq_zero_tateRep_H2 (x : continuousCohomology 2 (tateRep A L p)) :
    ∃ m : ℕ, m ≠ 0 ∧ m • x = 0 := by
  sorry

/-- **Standard result.** `H¹(G_L, T_pA)` is finitely generated over `ℤ_p` (Tate; Milne, *Arithmetic
Duality Theorems*, I.2). No Lean proof: Mathlib, TauCeti and openai/math have no local Tate duality
and no local cohomology of abelian varieties. -/
theorem finite_tateRep_H1 : Module.Finite ℤ_[p] (continuousCohomology 1 (tateRep A L p)) := by
  sorry

variable {A L p}

/-- **Standard result.** Local Tate duality for `V_pA`, as nondegeneracy: for a nondegenerate
equivariant pairing `e : T_pA × T_pA → ℤ_p(1)`, a class of `H¹(G_L, T_pA)` whose cup product with
every class vanishes is torsion. Rationally, `e` identifies `V_pA` with `V_pA^*(1)`, and the cup
product pairing `H¹(G_L, V) × H¹(G_L, V^*(1)) → H²(G_L, ℚ_p(1)) = ℚ_p` is perfect (Milne,
*Arithmetic Duality Theorems*, I.2); `H²(G_L, ℤ_p(1)) ≅ ℤ_p` is torsion free. No Lean proof:
Mathlib, TauCeti and openai/math have no local Tate duality and no local cohomology of abelian
varieties. -/
theorem exists_nsmul_eq_zero_of_forall_cup_eq_zero
    (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))
    (he : ∀ x, (∀ y, e.bil x y = 0) → x = 0) (x : continuousCohomology 1 (tateRep A L p))
    (hx : ∀ y, e.cup 1 1 x y = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ m • x = 0 := by
  sorry

/-- **Standard result.** The Kummer image is its own annihilator, up to torsion (fact 1 of the
comment on #650): for a nondegenerate equivariant pairing `e : T_pA × T_pA → ℤ_p(1)`, a class of
`H¹(G_L, T_pA)` whose cup product with every local Kummer class vanishes has a nonzero multiple in
the integral Kummer image. Rationally, `e` is an isomorphism `V ≅ V^*(1)` carrying `H¹_f(V)` onto
`H¹_f(V^*(1))`, its exact annihilator (Bloch–Kato, Proposition 3.8), and `H¹_f(V)` is the Kummer
image (Bloch–Kato, Example 3.11). For abelian varieties this is Tate's local duality (Milne,
*Arithmetic Duality Theorems*, I.3.4). No Lean proof: Mathlib, TauCeti and openai/math have no local
Tate duality and no local cohomology of abelian varieties. -/
theorem exists_nsmul_mem_kummerImage_of_forall_cup_kummer_eq_zero
    (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))
    (he : ∀ x, (∀ y, e.bil x y = 0) → x = 0) (x : continuousCohomology 1 (tateRep A L p))
    (hx : ∀ Q : A.Point L, e.cup 1 1 x (kummer A L p Q) = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ m • x ∈ kummerImage A L p := by
  sorry

/-- **Standard result.** The invariants detect `ℤ_p(1)`-classes: a class of `H²(G_L, ℤ_p(1))` whose
invariants vanish at every level is zero. That is, `H²(G_L, ℤ_p(1)) → lim H²(G_L, μ_{p^k}) ≅ ℤ_p` is
injective (Serre, *Local Fields*, XIII §3, with Kummer theory). No Lean proof: Mathlib, TauCeti and
openai/math have no computation of `H²(G_L, ℤ_p(1))`. -/
theorem eq_zero_of_forall_cycloInv_eq_zero (x : continuousCohomology 2 (cycloRep L p))
    (hx : ∀ k, cycloInv L p k x = 0) : x = 0 := by
  sorry

end Local

/-! ### Isotropy of the Kummer image -/

section KummerIsotropy

variable {k : Type} [Field k] [CharZero k] {A : AbVar k} {L : Type} [Field L] [Algebra k L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L]
  {p : ℕ} [Fact p.Prime]

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L] in
/-- `ζ ↦ ζ^p` relates consecutive levels: projecting `ℤ_p(1)` to `μ_{p^n}` and including it in
`(Lˢ)ˣ` is `p` times the same composite at level `n + 1`. -/
theorem cycloToMu_comp_muToUnits (n : ℕ) [NeZero ((p ^ n : ℕ) : L)]
    [NeZero ((p ^ (n + 1) : ℕ) : L)] :
    cycloToMu L p n ≫ muToUnits L (p ^ n) =
      p • (cycloToMu L p (n + 1) ≫ muToUnits L (p ^ (n + 1))) := by
  ext v
  let w : PadicTateTwist p (AlgebraicClosure L) := v
  change Additive.ofMul (muToUnitsHom L (p ^ n) (PadicTateTwist.proj n w).toMul) =
    p • Additive.ofMul (muToUnitsHom L (p ^ (n + 1)) (PadicTateTwist.proj (n + 1) w).toMul)
  apply Additive.toMul.injective
  rw [toMul_nsmul, toMul_ofMul, toMul_ofMul]
  refine Units.ext (Subtype.ext ?_)
  simp only [muToUnitsHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val,
    Units.val_mk0, SubmonoidClass.coe_pow, PadicTateTwist.coe_proj]
  rw [← PadicTateTwist.coe_tateModuleProj_succ_pow w n, Units.val_pow_eq_pow_val]

/-- The invariants at consecutive levels: `inv_n = p • inv_{n+1}` on `H²(G_L, ℤ_p(1))`. -/
theorem cycloInv_eq_nsmul_cycloInv_succ (n : ℕ) (x : continuousCohomology 2 (cycloRep L p)) :
    cycloInv L p n x = p • cycloInv L p (n + 1) x := by
  have hp := (Fact.out : p.Prime).ne_zero
  have : NeZero ((p ^ n : ℕ) : L) := ⟨Nat.cast_ne_zero.2 (pow_ne_zero n hp)⟩
  have : NeZero ((p ^ (n + 1) : ℕ) : L) := ⟨Nat.cast_ne_zero.2 (pow_ne_zero (n + 1) hp)⟩
  set y := (restrictScalarsIntEquiv (cycloRep L p) 2).symm x
  let F := cycloToMu L p (n + 1) ≫ muToUnits L (p ^ (n + 1))
  have hmap : ContinuousCohomology.coeffMap (p • F) 2 = p • ContinuousCohomology.coeffMap F 2 :=
    (ContinuousCohomology.continuousCohomologyFunctor ℤ (Field.absoluteGaloisGroup L) 2).map_nsmul
  have h := congrArg (fun φ ↦ φ.hom y) hmap
  simp only [F, TopModuleCat.hom_nsmul, ← cycloToMu_comp_muToUnits,
    ContinuousCohomology.coeffMap_comp] at h
  let b := AddMonoidHom.mk' (brInv L) (brInv_add L)
  change b (ContinuousCohomology.coeffMap (muToUnits L (p ^ n)) 2
      (ContinuousCohomology.coeffMap (cycloToMu L p n) 2 y)) =
    p • b (ContinuousCohomology.coeffMap (muToUnits L (p ^ (n + 1))) 2
      (ContinuousCohomology.coeffMap (cycloToMu L p (n + 1)) 2 y))
  rw [← map_nsmul]
  exact congrArg b h

/-- The invariant at level `p^n` lies in `p^{-n}ℤ/ℤ`. -/
theorem pow_nsmul_cycloInv (n : ℕ) (x : continuousCohomology 2 (cycloRep L p)) :
    p ^ n • cycloInv L p n x = 0 := by
  have : NeZero ((p ^ n : ℕ) : L) :=
    ⟨Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero)⟩
  exact nsmul_inv _

/-- The invariants at levels `n` and `n + a`: `inv_n = p^a • inv_{n+a}`. -/
theorem cycloInv_eq_pow_nsmul_cycloInv_add (n a : ℕ)
    (x : continuousCohomology 2 (cycloRep L p)) :
    cycloInv L p n x = p ^ a • cycloInv L p (n + a) x := by
  induction a with
  | zero => simp
  | succ a ih => rw [ih, cycloInv_eq_nsmul_cycloInv_succ, ← add_assoc, smul_smul, ← pow_succ]

/-- **`H²(G_L, ℤ_p(1))` is torsion free**, from `eq_zero_of_forall_cycloInv_eq_zero`: if `m • x = 0`
with `m = p^a u`, `p ∤ u`, then `inv_{n+a} x` is killed by `m` and by `p^{n+a}`, hence by `p^a`, and
`inv_n x = p^a • inv_{n+a} x = 0`. -/
theorem eq_zero_of_nsmul_eq_zero_cycloRep {m : ℕ} (hm : m ≠ 0)
    {x : continuousCohomology 2 (cycloRep L p)} (hx : m • x = 0) : x = 0 := by
  have hp : p.Prime := Fact.out
  refine eq_zero_of_forall_cycloInv_eq_zero x fun n ↦ ?_
  rw [cycloInv_eq_pow_nsmul_cycloInv_add n (m.factorization p)]
  set y := cycloInv L p (n + m.factorization p) x
  have h1 : m • y = 0 := by rw [← map_nsmul, hx, map_zero]
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1
    (addOrderOf_dvd_of_nsmul_eq_zero (pow_nsmul_cycloInv (n + m.factorization p) x))
  have hjm : j ≤ m.factorization p :=
    (hp.pow_dvd_iff_le_factorization hm).1 (hj ▸ addOrderOf_dvd_of_nsmul_eq_zero h1)
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (hj ▸ pow_dvd_pow p hjm)

/-- **Standard result.** The Kummer image is isotropic up to torsion: for every equivariant pairing
`e : T_pA × T_pA → ℤ_p(1)`, the cup product of two local Kummer classes is torsion in
`H²(G_L, ℤ_p(1))`. If the residue characteristic `ℓ` of `L` is not `p`, the Kummer classes are
already torsion: `A(L)` is a finite group times `ℤ_ℓ^{g [L : ℚ_ℓ]}` (A. Mattuck, Ann. of Math. 62
(1955)), and `H¹(G_L, T_pA)` is finitely generated over `ℤ_p`. If `ℓ = p`, write `V = T_pA ⊗ ℚ_p`;
then `H²(G_L, ℤ_p(1)) ⊗ ℚ_p = H²(G_L, ℚ_p(1))` (J. Tate, *Relations between K₂ and Galois
cohomology*, Invent. Math. 36 (1976), §2). The Kummer image spans `H¹_f(G_L, V)` (S. Bloch and
K. Kato, *L-functions and Tamagawa numbers of motives*, Example 3.11). The pairing `e` is a
`G_L`-map `V → V^*(1)`, which carries `H¹_f(V)` into `H¹_f(V^*(1))` since `H¹_f` is functorial,
and the cup product `H¹_f(V) × H¹_f(V^*(1)) → H²(G_L, ℚ_p(1))` vanishes (Bloch–Kato, Proposition
3.8). Searched Mathlib, TauCeti and openai/math (`H¹_f`, Bloch–Kato, `PadicTateTwist`): none has
`H¹_f`, local Tate duality or the local cohomology of abelian varieties. -/
theorem exists_nsmul_cup_kummer_kummer_eq_zero
    (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p)) (P Q : A.Point L) :
    ∃ m : ℕ, m ≠ 0 ∧ m • e.cup 1 1 (kummer A L p P) (kummer A L p Q) = 0 := by
  sorry

/-- **Standard result.** The Kummer image is isotropic: the cup product of two local Kummer classes
vanishes, for every equivariant pairing `e : T_pA × T_pA → ℤ_p(1)`. Rationally, the Kummer image is
`H¹_f` (Bloch–Kato, Example 3.11), `e` maps `H¹_f(V)` into `H¹_f(V^*(1))`, and these are orthogonal
(Bloch–Kato, Proposition 3.8): `exists_nsmul_cup_kummer_kummer_eq_zero`. And `H²(G_L, ℤ_p(1))` is
torsion free (`eq_zero_of_nsmul_eq_zero_cycloRep`). -/
theorem cup_kummer_kummer (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))
    (P Q : A.Point L) :
    e.cup 1 1 (kummer A L p P) (kummer A L p Q) = 0 := by
  obtain ⟨m, hm, h⟩ := exists_nsmul_cup_kummer_kummer_eq_zero e P Q
  exact eq_zero_of_nsmul_eq_zero_cycloRep hm h

end KummerIsotropy

/-! ### The completions at split places -/

/-- `ℚ_p` as an algebra over `K` through an embedding `σ : K →+* ℚ_p`. When `p` splits completely
in `K`, this is the completion of `K` at the place over `p` given by `σ`. -/
def EmbQp (p : ℕ) [Fact p.Prime] {K : Type} [Field K] (_σ : K →+* ℚ_[p]) : Type := ℚ_[p]

namespace EmbQp

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (σ : K →+* ℚ_[p])

instance : Field (EmbQp p σ) := inferInstanceAs (Field ℚ_[p])
instance : CharZero (EmbQp p σ) := inferInstanceAs (CharZero ℚ_[p])
instance : ValuativeRel (EmbQp p σ) := inferInstanceAs (ValuativeRel ℚ_[p])
instance : TopologicalSpace (EmbQp p σ) := inferInstanceAs (TopologicalSpace ℚ_[p])
instance : IsNonarchimedeanLocalField (EmbQp p σ) :=
  inferInstanceAs (IsNonarchimedeanLocalField ℚ_[p])
instance : Algebra K (EmbQp p σ) := σ.toAlgebra

end EmbQp

end

end SectionConjecture.Standard
