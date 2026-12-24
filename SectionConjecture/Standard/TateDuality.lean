import SectionConjecture.Standard.IsotropicRank
import SectionConjecture.Standard.KummerLocalization
import SectionConjecture.Standard.LocalInvariant
import SectionConjecture.PartI.LocalTower
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.LocalField
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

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

open ValuativeRel in
open scoped Valued in
/-- **Standard result.** `H⁰(G_L, T_pA) = 0` (draft §5, `splitglobal.tex` l.343 and §6,
`cuttest.tex` l.21). Each level of a fixed Tate vector descends to an `L`-point. These points
form a compatible division tower, which vanishes by separation by finite quotients. -/
theorem subsingleton_tateRep_H0 : Subsingleton (continuousCohomology 0 (tateRep A L p)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  let e := (ContinuousCohomology.zeroIso (tateRep A L p)).hom
  apply (ConcreteCategory.bijective_of_isIso e).injective
  rw [map_zero]
  let t : (tateRep A L p).ρ.invariants := e x
  let v : TateMod A L p := t.val
  have hd (n : ℕ) : ∃ P : A.Point L, A.map (toClosure k L) P = (TateModule.proj n v).val := by
    apply A.descent
    intro σ
    rw [← proj_tateRep (A := A) (L := L) (p := p) σ t.val n, t.property σ]
  choose P hP using hd
  have ht (n : ℕ) : p ^ n • P n = 0 := by
    apply A.map_injective (toClosure k L)
    rw [map_nsmul, hP, map_zero]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (TateModule.proj n v).property
  have hs (n : ℕ) : p • P (n + 1) = P n := by
    apply A.map_injective (toClosure k L)
    rw [map_nsmul, hP, hP]
    exact congrArg Subtype.val (TateModule.proj_succ v n)
  -- Equip the local field with the ultrametric norm inducing its given topology.
  let := IsTopologicalAddGroup.rightUniformSpace L
  have := isUniformAddGroup_of_addCommGroup (G := L)
  let : (Valued.v (R := L)).RankOne :=
    { hom' := (IsRankLeOne.nonempty.some.emb (R := L)).comp
        MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := IsRankLeOne.nonempty.some.strictMono.comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  have : ProperSpace L := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace L
  have hzero := PartI.eq_zero_of_compatible_tower
    (AV.Local.eq_zero_of_forall_nsmul_local (G := A)) (Fact.out : p.Prime) P ht hs
  change t = 0
  refine Subtype.ext (TateModule.ext fun n ↦ Subtype.ext ?_)
  change (TateModule.proj n v).val = 0
  rw [← hP, hzero, map_zero]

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

/-- **Standard result.** The Kummer image is isotropic: the cup product of two local Kummer classes
vanishes, for every equivariant pairing `e : T_pA × T_pA → ℤ_p(1)`. Rationally, the Kummer image is
`H¹_f` (Bloch–Kato, Example 3.11), `e` maps `H¹_f(V)` into `H¹_f(V^*(1))`, and these are orthogonal
(Bloch–Kato, Proposition 3.8); `H²(G_L, ℤ_p(1))` is torsion free. No Lean proof: Mathlib, TauCeti
and openai/math have no local Tate duality and no local cohomology of abelian varieties. -/
theorem cup_kummer_kummer (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))
    (P Q : A.Point L) :
    e.cup 1 1 (kummer A L p P) (kummer A L p Q) = 0 := by
  sorry

variable (L p) in
/-- **Standard result.** `H²(G_L, ℤ_p(1)) ≅ ℤ_p` for a nonarchimedean local field `L` of
characteristic zero. By local class field theory, `H²(G_L, μ_{p^k}) = Br(L)[p^k] ≅ ℤ/p^k` through
the invariant, compatibly in `k` (J.-P. Serre, *Local Fields*, Chapter XIII, §3); and the
continuous cohomology of `ℤ_p(1) = lim μ_{p^k}` is the limit of these, since the groups
`H¹(G_L, μ_{p^k}) = Lˣ/(Lˣ)^{p^k}` are finite, so that the `lim¹` term vanishes (J. Tate,
*Relations between K₂ and Galois cohomology*, Invent. Math. 36 (1976), §2). No Lean proof:
Mathlib, TauCeti and openai/math have no computation of `H²(G_L, ℤ_p(1))`. -/
theorem nonempty_linearEquiv_cycloRep_H2 :
    Nonempty (continuousCohomology 2 (cycloRep L p) ≃ₗ[ℤ_[p]] ℤ_[p]) := by
  sorry

variable (A L p) in
/-- **Standard result.** The integral Kummer image has half the rank of `H¹(G_L, T_pA)`, for `L` a
nonarchimedean local field of characteristic zero with residue characteristic `ℓ`. If `ℓ = p`, then
`A(L)` is a finite group times `ℤ_p^{g [L : ℚ_p]}` (A. Mattuck, *Abelian varieties over `p`-adic
ground fields*, Ann. of Math. 62 (1955), 92–119), the Kummer map is injective on `A(L)^∧_p` with
image the `ℤ_p`-span of the image of `A(L)`, and `dim H¹(G_L, V_pA) = 2g [L : ℚ_p]` by Tate's local
Euler characteristic formula, since `H⁰ = H² = 0` (J. S. Milne, *Arithmetic Duality Theorems*,
2nd ed., I.2.8; J.-P. Serre, *Galois Cohomology*, II.5.7, Theorem 5). If `ℓ ≠ p`, both ranks are
`0`. This is the rational form of the order count in the proof of Milne, *Arithmetic Duality
Theorems*, I.3.4. No Lean proof: Mathlib, TauCeti and openai/math have no local Tate duality and no
local cohomology of abelian varieties. -/
theorem finrank_tateRep_H1_eq_two_mul_finrank_kummerImage :
    Module.finrank ℤ_[p] (continuousCohomology 1 (tateRep A L p)) =
      2 * Module.finrank ℤ_[p] (kummerImage A L p) := by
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
  obtain ⟨f⟩ := nonempty_linearEquiv_cycloRep_H2 L p
  have := finite_tateRep_H1 A L p
  let B := (e.cup 1 1).compr₂ f.toLinearMap
  have hB : ∀ a b, B a b = 0 ↔ e.cup 1 1 a b = 0 := fun a b ↦ f.map_eq_zero_iff
  have hKer : ∀ y : continuousCohomology 1 (tateRep A L p),
      (∀ Q, B y (kummer A L p Q) = 0) → kummerImage A L p ≤ LinearMap.ker (B y) :=
    fun y hy ↦ Submodule.span_le.2 (by rintro _ ⟨Q, rfl⟩; exact hy Q)
  obtain ⟨a, ha0, ha⟩ := exists_smul_mem_of_forall_apply_eq_zero B (kummerImage A L p)
    (fun y hy ↦ by
      obtain ⟨m, hm0, hm⟩ := exists_nsmul_eq_zero_of_forall_cup_eq_zero e he y
        fun z ↦ (hB y z).1 (hy z)
      exact ⟨m, Nat.cast_ne_zero.2 hm0, by rw [Nat.cast_smul_eq_nsmul]; exact hm⟩)
    (fun b hb c hc ↦ by
      have hP : ∀ P, B (kummer A L p P) c = 0 := fun P ↦
        hKer _ (fun Q ↦ (hB _ _).2 (cup_kummer_kummer e P Q)) hc
      exact (show kummerImage A L p ≤ LinearMap.ker (B.flip c) from
        Submodule.span_le.2 (by rintro _ ⟨P, rfl⟩; exact hP P)) hb)
    (finrank_tateRep_H1_eq_two_mul_finrank_kummerImage A L p).le
    (fun c hc ↦ hKer x (fun Q ↦ (hB _ _).2 (hx Q)) hc)
  refine ⟨p ^ a.valuation, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, ?_⟩
  have hu : (↑(PadicInt.unitCoeff ha0)⁻¹ : ℤ_[p]) * a = ((p ^ a.valuation : ℕ) : ℤ_[p]) := by
    rw [Units.inv_mul_eq_iff_eq_mul, Nat.cast_pow]
    exact PadicInt.unitCoeff_spec ha0
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← hu, mul_smul]
  exact Submodule.smul_mem _ _ ha

/-- **Standard result.** The invariants detect `ℤ_p(1)`-classes: a class of `H²(G_L, ℤ_p(1))` whose
invariants vanish at every level is zero. That is, `H²(G_L, ℤ_p(1)) → lim H²(G_L, μ_{p^k}) ≅ ℤ_p` is
injective (Serre, *Local Fields*, XIII §3, with Kummer theory). No Lean proof: Mathlib, TauCeti and
openai/math have no computation of `H²(G_L, ℤ_p(1))`. -/
theorem eq_zero_of_forall_cycloInv_eq_zero (x : continuousCohomology 2 (cycloRep L p))
    (hx : ∀ k, cycloInv L p k x = 0) : x = 0 := by
  sorry

end Local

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
