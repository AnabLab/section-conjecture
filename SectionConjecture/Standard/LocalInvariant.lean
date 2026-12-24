import TauCeti.NumberTheory.ClassFieldTheory.Brauer.MaximalUnramified
import TauCeti.RingTheory.RootsOfUnity.Action
import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# The local invariant `inv_v`

Let `K` be a nonarchimedean local field, for instance the completion `w.adicCompletion K` of a
number field at a finite place (TauCeti's instance `isNonarchimedeanLocalField_adicCompletion`),
and `G_K = Field.absoluteGaloisGroup K`, the group of #682 and #689. TauCeti's Brauer group is
`Br K = H²(G_K, (Kˢ)ˣ)` on Mathlib's continuous cohomology (`TauCeti.ClassFieldTheory.Br`), and its
unramified part `Br(Kⁿʳ/K)` carries the invariant `unramifiedBrInv : Br(Kⁿʳ/K) ≃+ ℚ/ℤ`, normalized
by arithmetic Frobenius.

The **local invariant** `brInv K : Br K → ℚ/ℤ` is `unramifiedBrInv` on `Br(Kⁿʳ/K)` and `0` off it.
Every Brauer class of a local field is unramified (`unramifiedBr_eq_top`, a standard result that
TauCeti does not prove yet), so `brInv K` is in fact the invariant isomorphism (`brInv_add`,
`brInv_bijective`). Defining it this way keeps the `sorry` out of the data.

On `H²(G_K, μ_n)`, with `μ_n = μ_n(K̄)` the `n`-th roots of unity in `AlgebraicClosure K`
(`muRep K n`), the invariant `inv K n` is `brInv K` after the map induced by `μ_n ⊆ (Kˢ)ˣ`
(`muToUnits K n`, for `n ≠ 0` in `K`). This is `inv_v : H²(G_{K_v}, μ_n) → ℚ/ℤ`, behind local
duality and reciprocity in the proof of Lemma 5.3 (`lem:kcost`, `splitglobal.tex` l.483–497; #706)
and the "local invariant" in the trace of l.333–334. It is step INV (#699) of the plan for the
proof of Theorem 5.1.

The definition follows CBirkbeck's suggestion on #650.
-/

open TauCeti TauCeti.ClassFieldTheory CategoryTheory

namespace SectionConjecture.Standard

noncomputable section

section Torsion

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : TopRep ℤ G}

/-- Continuous cohomology in degree two with coefficients killed by `m` is killed by `m`. -/
theorem nsmul_continuousCohomology_two_eq_zero {m : ℕ} (hX : ∀ v : X, m • v = 0)
    (x : continuousCohomology 2 X) : m • x = 0 := by
  obtain ⟨z, rfl⟩ := (TopRep.homogeneousCochains X).homologyπ_surjective 2 x
  rw [← map_nsmul]
  convert map_zero (TopRep.homogeneousCochains X |>.homologyπ 2).hom
  apply (TopRep.homogeneousCochains X).iCycles_injective 2
  rw [map_nsmul, map_zero]
  apply Subtype.ext
  ext g h k
  exact hX _

end Torsion

section Brauer

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

open Classical in
/-- **The local invariant** `Br K → ℚ/ℤ`: TauCeti's invariant `unramifiedBrInv` on the unramified
Brauer group, and `0` off it. Since every Brauer class is unramified (`unramifiedBr_eq_top`), it is
the invariant isomorphism (`brInv_add`, `brInv_bijective`). -/
def brInv (x : Br K) : AddCircle (1 : ℚ) :=
  if h : x ∈ unramifiedBr K then unramifiedBrInv K ⟨x, h⟩ else 0

variable {K} in
/-- On an unramified class, `brInv` is TauCeti's invariant. -/
theorem brInv_of_mem {x : Br K} (h : x ∈ unramifiedBr K) :
    brInv K x = unramifiedBrInv K ⟨x, h⟩ := by
  simp [brInv, h]

/-- **Standard result.** Every Brauer class of a nonarchimedean local field is split by an
unramified extension: `Br(Kⁿʳ/K) = Br K`, because the Brauer group of the maximal unramified
extension vanishes. J.-P. Serre, *Local Fields*, Chapter XII, §1; J. W. S. Cassels and
A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter VI (Serre, *Local Class Field Theory*),
§1.1. TauCeti's `unramifiedBrInv` (`ClassFieldTheory/Brauer/MaximalUnramified.lean`) stops short
of it. -/
theorem unramifiedBr_eq_top : unramifiedBr K = ⊤ := by
  sorry

/-- Every Brauer class of a local field is unramified. -/
theorem mem_unramifiedBr (x : Br K) : x ∈ unramifiedBr K := by
  rw [unramifiedBr_eq_top]
  exact AddSubgroup.mem_top x

/-- `brInv` is TauCeti's invariant, composed with `Br K = Br(Kⁿʳ/K)`. -/
theorem brInv_eq_comp :
    brInv K = unramifiedBrInv K ∘ fun x ↦ (⟨x, mem_unramifiedBr K x⟩ : unramifiedBr K) :=
  funext fun x ↦ brInv_of_mem (mem_unramifiedBr K x)

/-- The local invariant is additive. -/
theorem brInv_add (x y : Br K) : brInv K (x + y) = brInv K x + brInv K y := by
  simp only [brInv_eq_comp, Function.comp_apply, ← map_add]
  rfl

/-- The local invariant is a bijection `Br K → ℚ/ℤ`. -/
theorem brInv_bijective : Function.Bijective (brInv K) := by
  rw [brInv_eq_comp]
  exact (unramifiedBrInv K).bijective.comp
    ⟨fun _ _ h ↦ congrArg Subtype.val h, fun y ↦ ⟨y, rfl⟩⟩

end Brauer

section RootsOfUnity

variable (K : Type) [Field K]

/-- The `n`-th roots of unity `μ_n(K̄)` in `AlgebraicClosure K`, written additively. -/
abbrev MuCoeff (n : ℕ) : Type := Additive (rootsOfUnity n (AlgebraicClosure K))

variable (n : ℕ)

instance : TopologicalSpace (MuCoeff K n) := ⊥

instance : DiscreteTopology (MuCoeff K n) := ⟨rfl⟩

/-- `G_K` acts on `(K̄)ˣ` through its action on `K̄`. -/
local instance : MulDistribMulAction (Field.absoluteGaloisGroup K) (AlgebraicClosure K)ˣ :=
  inferInstanceAs (MulDistribMulAction (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) _)

/-- **`μ_n(K̄)` as a discrete representation** of `G_K = Field.absoluteGaloisGroup K` over `ℤ`. -/
def muRep : TopRep ℤ (Field.absoluteGaloisGroup K) :=
  ofDiscreteModule ℤ (Field.absoluteGaloisGroup K) (MuCoeff K n)

variable {K n}

/-- `σ ∈ G_K` acts on `μ_n(K̄)` by `ζ ↦ σ ζ`. -/
theorem muRep_ρ_apply (σ : Field.absoluteGaloisGroup K) (ζ : muRep K n) :
    (((Additive.toMul ((muRep K n).ρ σ ζ : MuCoeff K n) : rootsOfUnity n (AlgebraicClosure K)) :
      (AlgebraicClosure K)ˣ) : AlgebraicClosure K) =
      DFunLike.coe (F := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) σ
        (((Additive.toMul (ζ : MuCoeff K n) : rootsOfUnity n (AlgebraicClosure K)) :
          (AlgebraicClosure K)ˣ) : AlgebraicClosure K) :=
  rfl

variable [NeZero (n : K)]

/-- An `n`-th root of unity of `K̄` is separable over `K` when `n ≠ 0` in `K`. -/
theorem mem_separableClosure_of_mem_rootsOfUnity (ζ : rootsOfUnity n (AlgebraicClosure K)) :
    ((ζ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) ∈
      separableClosure K (AlgebraicClosure K) := by
  rw [mem_separableClosure_iff]
  have hsep : (Polynomial.X ^ n - Polynomial.C (1 : K)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 (NeZero.ne _) one_ne_zero
  refine hsep.of_dvd (minpoly.dvd K _ ?_)
  have h := (mem_rootsOfUnity n (ζ : (AlgebraicClosure K)ˣ)).mp ζ.2
  have h' : ((ζ : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  simp [h']

variable (K n)

/-- `μ_n(K̄) ⊆ (Kˢ)ˣ`, as a homomorphism. -/
def muToUnitsHom : rootsOfUnity n (AlgebraicClosure K) →* (SeparableClosure K)ˣ where
  toFun ζ := Units.mk0 ⟨_, mem_separableClosure_of_mem_rootsOfUnity ζ⟩ fun h ↦
    (ζ : (AlgebraicClosure K)ˣ).ne_zero (congrArg Subtype.val h)
  map_one' := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)

/-- **The inclusion `μ_n(K̄) ⊆ (Kˢ)ˣ`** as a morphism of representations of `G_K`, for `n ≠ 0` in
`K`. -/
def muToUnits : muRep K n ⟶ unitsRep K :=
  TopRep.ofHom
    { toLinearMap := (muToUnitsHom K n).toAdditive.toIntLinearMap
      cont := continuous_of_discreteTopology
      isIntertwining' σ := by
        ext ζ
        apply Additive.toMul.injective
        refine Units.ext (Subtype.ext ?_)
        change (((Additive.toMul ((muRep K n).ρ σ ζ : MuCoeff K n) :
            rootsOfUnity n (AlgebraicClosure K)) : (AlgebraicClosure K)ˣ) : AlgebraicClosure K) =
          (absoluteGaloisGroupRestrictEquiv K σ ⟨_, mem_separableClosure_of_mem_rootsOfUnity
            (Additive.toMul (ζ : MuCoeff K n))⟩ : AlgebraicClosure K)
        exact (muRep_ρ_apply σ ζ).trans (coe_absoluteGaloisGroupRestrictEquiv_apply (K := K) σ
          ⟨_, mem_separableClosure_of_mem_rootsOfUnity (Additive.toMul (ζ : MuCoeff K n))⟩).symm }

/-- **The local invariant** `inv_v : H²(G_K, μ_n) → ℚ/ℤ`: the invariant of the image of a class
in the Brauer group `H²(G_K, (Kˢ)ˣ)`, for `n ≠ 0` in `K`. -/
def inv [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (x : continuousCohomology 2 (muRep K n)) : AddCircle (1 : ℚ) :=
  brInv K (ContinuousCohomology.coeffMap (muToUnits K n) 2 x)

variable {K n} [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The local invariant on `H²(G_K, μ_n)` is additive. -/
theorem inv_add (x y : continuousCohomology 2 (muRep K n)) :
    inv K n (x + y) = inv K n x + inv K n y := by
  simp only [inv, map_add, brInv_add]

/-- The local invariant on `H²(G_K, μ_n)` takes values in `(1/n)ℤ/ℤ`. -/
theorem nsmul_inv (x : continuousCohomology 2 (muRep K n)) : n • inv K n x = 0 := by
  have h0 : inv K n 0 = 0 := by
    have := inv_add (K := K) (n := n) 0 0
    rwa [add_zero, left_eq_add] at this
  have hsmul (k : ℕ) : inv K n (k • x) = k • inv K n x := by
    induction k with
    | zero => simpa using h0
    | succ k ih => rw [succ_nsmul, inv_add, ih, succ_nsmul]
  rw [← hsmul, nsmul_continuousCohomology_two_eq_zero (fun v ↦ ?_) x, h0]
  apply Additive.toMul.injective
  exact Subtype.ext ((mem_rootsOfUnity n _).mp (Additive.toMul (v : MuCoeff K n)).2)

end RootsOfUnity

end

end SectionConjecture.Standard
