import SectionConjecture.Standard.KummerLocalization
import SectionConjecture.Standard.LocalInvariant
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.LocalField

/-!
# Local Tate duality and global reciprocity for `V_pA` (statements)

The duality statements that the proof of Theorem 5.1 uses (item LD of the plan on #557, #706),
in the form posted on #706. They take the pairing on the Tate module as a parameter, so they do
not depend on the construction of the Weil pairing (#700).

**Coefficients.** `cycloRep L p` is `ℤ_p(1) = T_p(L̄ˣ)`, the Tate module of the units of an
algebraic closure, as a topological representation of `G_L` over `ℤ_p`. `globalCycloRep K Kb p` is
the same over `Gal(K̄/K)`, and `locCyclo ι n` localizes its cohomology along `ι : K̄ → L̄`, as
`locTate` does for `T_pA` (`Standard/KummerLocalization.lean`).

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

Global, for an abelian variety over a number field `K` in which `p` splits completely, so that
the places over `p` are the embeddings `σ : K →+* ℚ_p` (`EmbQp p σ` is `ℚ_p` as a `K`-algebra
through `σ`):
* `finsum_cycloInv_locCyclo_cup_globalKummer`: reciprocity against Kummer classes of global points
  (fact 2 of the comment on #650). It holds for every class of `H¹(Gal(K̄/K), T_pA)`, not only for
  those unramified outside a finite set: at the places not above `p` the Kummer class is torsion
  and `H²(K_v, ℤ_p(1))` is torsion free, so they contribute nothing. It holds for every
  equivariant pairing.

Poitou–Tate in its self-annihilator form, which `eq:pt` (#708) needs over fields in which `p` need
not split, is not stated here.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §2 (local Tate duality), §3
  (abelian varieties over local fields) and §6 (global reciprocity, I.6.15).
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

/-- `ℤ_p(1) = T_p(Ωˣ)`, the Tate module of the units of `Ω`, written additively. -/
abbrev CycloMod := TateModule p (Additive Ωˣ)

/-- The action of `σ ∈ Gal(Ω/K)` on `Ωˣ`, written additively. -/
def unitsAct (σ : Ω ≃ₐ[K] Ω) : Additive Ωˣ →+ Additive Ωˣ :=
  (Units.map (σ : Ω →* Ω)).toAdditive

/-- The action of `σ ∈ Gal(Ω/K)` on `ℤ_p(1) = T_p(Ωˣ)`. -/
def cycloAction (σ : Ω ≃ₐ[K] Ω) : CycloMod Ω p →L[ℤ_[p]] CycloMod Ω p where
  toLinearMap := TateModule.mapLinearMap (unitsAct K Ω σ)
  cont := TateModule.continuous_map _

/-- **`ℤ_p(1) = T_p(Ωˣ)` as a topological representation** of `Gal(Ω/K)` over `ℤ_p`. -/
def galCycloRep : TopRep ℤ_[p] (Ω ≃ₐ[K] Ω) :=
  TopRep.of (ContRepresentation.ofMonoidHom
    { toFun := cycloAction K Ω p
      map_one' := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (Units.ext rfl)
      map_mul' _ _ := ContinuousLinearMap.ext fun _ ↦ TateModule.ext fun _ ↦ Subtype.ext
        (Units.ext rfl) })

variable {K Ω p}

/-- The action on `ℤ_p(1)` is levelwise the action on `Ωˣ`. -/
theorem proj_galCycloRep (σ : Ω ≃ₐ[K] Ω) (x : galCycloRep K Ω p) (n : ℕ) :
    ((Additive.toMul (TateModule.proj n ((galCycloRep K Ω p).ρ σ x) : Additive Ωˣ) : Ωˣ) : Ω) =
      σ ((Additive.toMul (TateModule.proj n (x : CycloMod Ω p) : Additive Ωˣ) : Ωˣ) : Ω) :=
  rfl

variable (K Ω p)

/-- The action of `Gal(Ω/K)` on `ℤ_p(1)` is jointly continuous, for an algebraic closure `Ω` of
`K`. -/
theorem continuous_galCycloRep [IsAlgClosure K Ω] :
    Continuous fun q : (Ω ≃ₐ[K] Ω) × galCycloRep K Ω p ↦ (galCycloRep K Ω p).ρ q.1 q.2 := by
  refine TateModule.continuous_iff.2 fun n ↦ (IsLocallyConstant.iff_eventually_eq _).2 ?_
  rintro ⟨τ, x⟩
  filter_upwards [(eventually_apply_eq_gal Ω τ ((Additive.toMul (TateModule.proj n
      (x : CycloMod Ω p) : Additive Ωˣ) : Ωˣ) : Ω)).prodMk_nhds
        ((TateModule.isLocallyConstant_proj n).eventually_eq x)] with q hq
  refine Subtype.ext (Units.ext ?_)
  change q.1 ((Additive.toMul (TateModule.proj n (q.2 : CycloMod Ω p) : Additive Ωˣ) : Ωˣ) : Ω) =
    τ ((Additive.toMul (TateModule.proj n (x : CycloMod Ω p) : Additive Ωˣ) : Ωˣ) : Ω)
  rw [hq.2]
  exact hq.1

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

/-- The `p^k`-torsion of `L̄ˣ`, written additively, is `μ_{p^k}(L̄)`. -/
def levelToMu (k : ℕ) :
    TateModuleLevel p (Additive (AlgebraicClosure L)ˣ) k →+ MuCoeff L (p ^ k) where
  toFun x := Additive.ofMul ⟨Additive.toMul (x : Additive (AlgebraicClosure L)ˣ), by
    rw [mem_rootsOfUnity]
    exact congrArg Additive.toMul (AddSubgroup.torsionBy.nsmul_iff.mp x.2)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **The projection `ℤ_p(1) → μ_{p^k}`**, as a morphism of representations of `G_L` over `ℤ`
from the underlying additive representation of `ℤ_p(1)`. -/
def cycloToMu (k : ℕ) : TopRep.restrictScalarsInt.obj (cycloRep L p) ⟶ muRep L (p ^ k) :=
  TopRep.ofHom
    { toLinearMap := ((levelToMu L p k).comp (TateModule.proj k)).toIntLinearMap
      cont := ((TateModule.isLocallyConstant_proj k).comp (levelToMu L p k)).continuous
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

/-- **`H⁰(G_L, T_pA) = 0`**: the fixed points of `T_pA` are `T_p(A(L))`, which vanishes because
`A(L)` has finite `p`-power torsion. -/
theorem subsingleton_tateRep_H0 : Subsingleton (continuousCohomology 0 (tateRep A L p)) := by
  sorry

/-- **`H²(G_L, T_pA)` is torsion**: it is finite, dual to the `p`-power torsion of the dual abelian
variety over `L` (Milne, *Arithmetic Duality Theorems*, I.2 and I.3). -/
theorem exists_nsmul_eq_zero_tateRep_H2 (x : continuousCohomology 2 (tateRep A L p)) :
    ∃ m : ℕ, m ≠ 0 ∧ m • x = 0 := by
  sorry

/-- **`H¹(G_L, T_pA)` is finitely generated over `ℤ_p`** (Tate; Milne, *Arithmetic Duality
Theorems*, I.2). -/
theorem finite_tateRep_H1 : Module.Finite ℤ_[p] (continuousCohomology 1 (tateRep A L p)) := by
  sorry

variable {A L p}

/-- **Local Tate duality for `V_pA`**, as nondegeneracy: for a nondegenerate equivariant pairing
`e : T_pA × T_pA → ℤ_p(1)`, a class of `H¹(G_L, T_pA)` whose cup product with every class vanishes
is torsion. Rationally, `e` identifies `V_pA` with `V_pA^*(1)`, and the cup product pairing
`H¹(G_L, V) × H¹(G_L, V^*(1)) → H²(G_L, ℚ_p(1)) = ℚ_p` is perfect (Milne, *Arithmetic Duality
Theorems*, I.2); `H²(G_L, ℤ_p(1)) ≅ ℤ_p` is torsion free. -/
theorem exists_nsmul_eq_zero_of_forall_cup_eq_zero
    (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))
    (he : ∀ x, (∀ y, e.bil x y = 0) → x = 0) (x : continuousCohomology 1 (tateRep A L p))
    (hx : ∀ y, e.cup 1 1 x y = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ m • x = 0 := by
  sorry

/-- **The Kummer image is isotropic**: the cup product of two local Kummer classes vanishes, for
every equivariant pairing `e : T_pA × T_pA → ℤ_p(1)`. Rationally, the Kummer image is `H¹_f`
(Bloch–Kato, Example 3.11), `e` maps `H¹_f(V)` into `H¹_f(V^*(1))`, and these are orthogonal
(Bloch–Kato, Proposition 3.8); `H²(G_L, ℤ_p(1))` is torsion free. -/
theorem cup_kummer_kummer (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))
    (P Q : A.Point L) :
    e.cup 1 1 (kummer A L p P) (kummer A L p Q) = 0 := by
  sorry

/-- **The Kummer image is its own annihilator, up to torsion** (fact 1 of the comment on #650):
for a nondegenerate equivariant pairing `e : T_pA × T_pA → ℤ_p(1)`, a class of `H¹(G_L, T_pA)`
whose cup product with every local Kummer class vanishes has a nonzero multiple in the integral
Kummer image. Rationally, `e` is an isomorphism `V ≅ V^*(1)` carrying `H¹_f(V)` onto
`H¹_f(V^*(1))`, its exact annihilator (Bloch–Kato, Proposition 3.8), and `H¹_f(V)` is the Kummer
image (Bloch–Kato, Example 3.11). For abelian varieties this is Tate's local duality
(Milne, *Arithmetic Duality Theorems*, I.3.4). -/
theorem exists_nsmul_mem_kummerImage_of_forall_cup_kummer_eq_zero
    (e : TopPairing (tateRep A L p) (tateRep A L p) (cycloRep L p))
    (he : ∀ x, (∀ y, e.bil x y = 0) → x = 0) (x : continuousCohomology 1 (tateRep A L p))
    (hx : ∀ Q : A.Point L, e.cup 1 1 x (kummer A L p Q) = 0) :
    ∃ m : ℕ, m ≠ 0 ∧ m • x ∈ kummerImage A L p := by
  sorry

/-- **The invariants detect `ℤ_p(1)`-classes**: a class of `H²(G_L, ℤ_p(1))` whose invariants
vanish at every level is zero. That is, `H²(G_L, ℤ_p(1)) → lim H²(G_L, μ_{p^k}) ≅ ℤ_p` is injective
(Serre, *Local Fields*, XIII §3, with Kummer theory). -/
theorem eq_zero_of_forall_cycloInv_eq_zero (x : continuousCohomology 2 (cycloRep L p))
    (hx : ∀ k, cycloInv L p k x = 0) : x = 0 := by
  sorry

end Local

/-! ### Reciprocity against global points -/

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

section Global

variable {K : Type} [Field K] [NumberField K] (A : AbVar K) (Kb : Type) [Field Kb] [Algebra K Kb]
  [IsAlgClosure K Kb] (p : ℕ) [Fact p.Prime]

/-- **Reciprocity against Kummer classes of global points** (fact 2 of the comment on #650). Let
`p` split completely in `K`, so that the places over `p` are the embeddings `σ : K →+* ℚ_p`, with
completion `EmbQp p σ`, and let `ι σ : K̄ → ℚ̄_p` extend `σ`. For every equivariant pairing
`e : T_pA × T_pA → ℤ_p(1)`, every `c ∈ H¹(Gal(K̄/K), T_pA)` and `Q ∈ A(K)`, the local invariants of
`c ∪ κ(Q)` at the places over `p` sum to zero, at every level `p^k`.

This is the sum formula of Albert–Brauer–Hasse–Noether for the levels of the global class
`c ∪ κ(Q) ∈ H²(Gal(K̄/K), ℤ_p(1))` (Milne, *Arithmetic Duality Theorems*, I.6.15). The other places
contribute nothing: at a finite place `v ∤ p` the Kummer class of `Q` is torsion and
`H²(K_v, ℤ_p(1)) ≅ ℤ_p` is torsion free, and at the infinite places `H²(K_v, ℤ_p(1)) = 0`. -/
theorem finsum_cycloInv_locCyclo_cup_globalKummer
    (hsplit : Nat.card (K →+* ℚ_[p]) = Module.finrank ℚ K)
    (e : TopPairing (globalTateRep A Kb p) (globalTateRep A Kb p) (globalCycloRep K Kb p))
    (ι : ∀ σ : K →+* ℚ_[p], Kb →ₐ[K] AlgebraicClosure (EmbQp p σ))
    (c : continuousCohomology 1 (globalTateRep A Kb p)) (Q : A.Point K) (k : ℕ) :
    ∑ᶠ σ : K →+* ℚ_[p], cycloInv (EmbQp p σ) p k
      (locCyclo (ι σ) 2 (e.cup 1 1 c (globalKummer A Kb p Q))) = 0 := by
  sorry

end Global

end

end SectionConjecture.Standard
