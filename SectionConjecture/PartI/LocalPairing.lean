import SectionConjecture.PartI.MetroClasses
import SectionConjecture.PartI.OuterGalS
import SectionConjecture.Standard.GaloisLocalization
import SectionConjecture.Standard.StrongCompleteness
import SectionConjecture.Standard.OrbitShapiro
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
import SectionConjecture.Foundations.TopGenExtension
import SectionConjecture.Standard.LocalGaloisGeneration
import SectionConjecture.PartI.LocalPDOpen

/-!
# The local pairing in the regular representation is perfect (P2)

Draft §5, splitglobal.tex l.328–346, step P2 (#707) of the plan for Theorem 5.1. For a finite
extension `k` of `ℚ_ℓ` over `K` (in the draft `k = K_v`), the local group `Π_v` is the pullback of
`Π` along the decomposition map `G_k → G_K → G`. For an open subgroup `P` of `Γ` (in the draft
`P_j`), the coefficients are `ℚ_p[Γ/P](1)`, restricted to `Π_v`: "Use on this local group the cup
pairing from the regular dot product, followed by the trace `H⁴(Π_v, ℚ_p(2)) ≃ ℚ_p`. […] It is
perfect."

* `ratPermRep s χ P`: the representation `ℚ_p[Γ/P](1)` of `Π`, functions on `Γ/P` with `Π`
  acting through `Γ` by translation and twisted by `χ`.
* `ratTwistRep χ e`: the representation `ℚ_p(χ^e)` of `Π`. For `e = 2` and the cyclotomic `χ`
  this is `ℚ_p(2)`.
* `dotPairing s χ P`: the regular dot product `ℚ_p[Γ/P](1) × ℚ_p[Γ/P](1) → ℚ_p(2)`,
  `(φ, ψ) ↦ ∑ₓ φ(x) ψ(x)`, as a `TopPairing`.
* `mulPairing χ`: the product `ℚ_p(χ) × ℚ_p(χ) → ℚ_p(χ²)`.
* `localPairing_perfect`: restricted to `Π_v`, `H²` is finite dimensional, `H⁴` with
  coefficients `ℚ_p(2)` is one dimensional, and the cup product `H² × H² → H⁴` is perfect.
  Perfectness is stated without the trace: both kernels of the pairing are zero. Since `H⁴` is
  a line, any isomorphism `H⁴ ≃ ℚ_p` then gives a perfect pairing into `ℚ_p`.

## Proof

* `localPD_of_isOpen` (`sorry`): every open subgroup `U` of `Π_v` satisfies duality in the
  middle degree for `ℚ_p(1)` (Hochschild–Serre and local Tate duality, l.337–346).
* `dotPairing_res_perfect_of_forall_isOpen`: Shapiro's lemma turns this into the
  statement for `ℚ_p[Γ/P](1)` (l.333–337), once `Π_v` acts continuously on `Γ/P`.
* The action is continuous because `Π_v` is topologically finitely generated
  (`isTopologicallyFinitelyGenerated_localGroup`, from the finite generation of `G_k`,
  `Standard.isTopologicallyFinitelyGenerated_absoluteGaloisGroup`) and its subgroups of finite
  index are open (`Standard.isOpen_of_finiteIndex`, Nikolov–Segal). This is needed since `π` is
  not assumed continuous.
* The right kernel vanishes by dimension count (`LinearMap.flip_injective_of_finrank_eq_one`).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Standard ContRepresentation PartI

open scoped Semidirect

section Rep

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ρ : G →* ContinuousOut D}
  (p : ℕ) [Fact p.Prime]

/-- The character `χ` with values in `ℚ_p`. -/
def ratChar (χ : G →* ℤ_[p]ˣ) : G →* ℚ_[p]ˣ :=
  (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom).comp χ

/-- The action of `Γ` on `ℚ_p`-valued functions on `Γ ⧸ H`: `(γ • φ)(x) = φ(γ⁻¹ • x)`. -/
def ratPermAction (H : Subgroup (Gamma ρ)) :
    Gamma ρ →* ((Gamma ρ ⧸ H → ℚ_[p]) →L[ℚ_[p]] (Gamma ρ ⧸ H → ℚ_[p])) where
  toFun g := ContinuousLinearMap.pi fun x ↦ ContinuousLinearMap.proj (g⁻¹ • x)
  map_one' := by
    ext φ x
    simp
  map_mul' g h := by
    ext φ x
    simp [mul_smul]

variable (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)

/-- **The permutation module `ℚ_p[Γ/P](1)`** as a representation of `Π` (draft §5,
splitglobal.tex l.313–319): functions on `Γ/P`, with `Π` acting through `Γ` by translation,
twisted by `χ`. -/
abbrev ratPermRep (P : Subgroup (Gamma ρ)) : TopRep ℚ_[p] (OuterPullback ρ) :=
  twistRep ((ratChar p χ).comp (OuterPullback.proj ρ))
    (TopRep.res (AbelianSplitting.toGammaHom ρ s)
      (TopRep.of (ContRepresentation.ofMonoidHom (ratPermAction p P))))

/-- The representation `ℚ_p(χ^e)` of `Π`. -/
abbrev ratTwistRep (e : ℕ) : TopRep ℚ_[p] (OuterPullback ρ) :=
  twistRep (((ratChar p χ) ^ e).comp (OuterPullback.proj ρ))
    (trivialRep ℚ_[p] ℚ_[p] (OuterPullback ρ))

open scoped Classical in
/-- **The regular dot product** `ℚ_p[Γ/P](1) × ℚ_p[Γ/P](1) → ℚ_p(2)`, `(φ, ψ) ↦ ∑ₓ φ(x) ψ(x)`
(draft §5, splitglobal.tex l.328–330), for `P` of finite index. -/
def dotPairing (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)] :
    TopPairing (ratPermRep p s χ P) (ratPermRep p s χ P) (ratTwistRep p χ 2) :=
  letI := Fintype.ofFinite (Gamma ρ ⧸ P)
  { bil := LinearMap.mk₂ ℚ_[p] (fun φ ψ : Gamma ρ ⧸ P → ℚ_[p] ↦ ∑ x, φ x * ψ x)
      (fun φ φ' ψ ↦ by simp [add_mul, Finset.sum_add_distrib])
      (fun c φ ψ ↦ by simp [Finset.mul_sum, mul_assoc])
      (fun φ ψ ψ' ↦ by simp [mul_add, Finset.sum_add_distrib])
      (fun c φ ψ ↦ by simp [Finset.mul_sum, mul_left_comm])
    cont := by
      refine continuous_finsetSum _ fun x _ ↦ ?_
      exact ((continuous_apply x).comp continuous_fst).mul
        ((continuous_apply x).comp continuous_snd)
    equivariant := fun g φ ψ ↦ by
      set c := ((ratChar p χ (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p])
      set γ := AbelianSplitting.toGammaHom ρ s g
      change ∑ x, (c • φ (γ⁻¹ • x)) * (c • ψ (γ⁻¹ • x)) =
        (((ratChar p χ ^ 2) (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) • ∑ x, φ x * ψ x
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (MulAction.toPerm γ⁻¹) _ _ fun x ↦ ?_
      simp only [MulAction.toPerm_apply, smul_eq_mul, pow_two, Units.val_mul,
        MonoidHom.mul_apply, c]
      ring }

/-- **The product** `ℚ_p(χ) × ℚ_p(χ) → ℚ_p(χ²)`, `(a, b) ↦ a b`, as a `TopPairing`. On an
open subgroup of `Π_v` its cup product `H² × H² → H⁴` is the pairing of one summand in the
proof of `localPairing_perfect` (draft §5, splitglobal.tex l.333–337). -/
def mulPairing :
    TopPairing (ratTwistRep (ρ := ρ) p χ 1) (ratTwistRep p χ 1) (ratTwistRep p χ 2) where
  bil := LinearMap.mul ℚ_[p] ℚ_[p]
  cont := continuous_mul
  equivariant g a b := by
    change (((ratChar p χ ^ 1) (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) • a *
        ((((ratChar p χ ^ 1) (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) • b) =
      (((ratChar p χ ^ 2) (OuterPullback.proj ρ g) : ℚ_[p]ˣ) : ℚ_[p]) • (a * b)
    simp only [smul_eq_mul, pow_two, pow_one, Units.val_mul, MonoidHom.mul_apply]
    ring

/-- **Shapiro's lemma for the regular pairing** (draft §5, splitglobal.tex l.333–337: "Under
Shapiro the pairing is the sum of the local pairings, since multiplication of functions on a coset
set followed by summation gives cup product followed by transfer, and traces commute with
transfer"). Let `Q` be a profinite group with a homomorphism `w : Q → Π` such that the
stabilizers of the action of `Q` on `Γ/P` are open and the character `χ` is continuous on `Q`.
Suppose that every open subgroup `U` of `Q` satisfies duality in the middle degree for `ℚ_p(χ)`:
`H²(U, ℚ_p(χ))` is finite dimensional, `H⁴(U, ℚ_p(χ²))` is a line, and the cup product of
`mulPairing` has zero left kernel. Then the same holds for `Q` with the coefficients
`ℚ_p[Γ/P](χ)` and the regular dot product.

Proof: `ℚ_p[Γ/P](χ)` is the sum over the orbits `Q x` of `ℚ_p[Q/Q_x](χ)`, orthogonal for the dot
product, and `ℚ_p[Q/Q_x](χ)` is induced from `ℚ_p(χ)` on the open stabilizer `Q_x`. By Shapiro's
lemma (J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Prop. 1.6.4)
`H²(Q, ℚ_p[Q/Q_x](χ)) ≅ H²(Q_x, ℚ_p(χ))`, and under it the dot product followed by summation is
the cup product on `Q_x` followed by corestriction (projection formula, ibid. Prop. 1.5.3 (iv)).
Corestriction `H⁴(Q_x, ℚ_p(χ²)) → H⁴(Q, ℚ_p(χ²))` is an isomorphism: both are lines, and it is
surjective since `cor ∘ res` is multiplication by the index. The case `U = Q` gives the line
`H⁴(Q, ℚ_p(χ²))`. -/
theorem dotPairing_res_perfect_of_forall_isOpen (P : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ P)]
    {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    [T2Space Q] [TotallyDisconnectedSpace Q] (w : Q →* OuterPullback ρ)
    (hχw : Continuous fun q ↦ ((ratChar p χ (OuterPullback.proj ρ (w q)) : ℚ_[p]ˣ) : ℚ_[p]))
    (hw : ∀ x : Gamma ρ ⧸ P,
      IsOpen (((MulAction.stabilizer (Gamma ρ) x).comap ((AbelianSplitting.toGammaHom ρ s).comp
        w) : Subgroup Q) : Set Q))
    (hPD : ∀ U : Subgroup Q, IsOpen (U : Set Q) →
      FiniteDimensional ℚ_[p]
          (continuousCohomology 2 (TopRep.res (w.comp U.subtype) (ratTwistRep p χ 1))) ∧
        Module.finrank ℚ_[p]
          (continuousCohomology (2 + 2) (TopRep.res (w.comp U.subtype) (ratTwistRep p χ 2))) = 1 ∧
        Function.Injective (((mulPairing (ρ := ρ) p χ).res (w.comp U.subtype)).cup 2 2)) :
    FiniteDimensional ℚ_[p] (continuousCohomology 2 (TopRep.res w (ratPermRep p s χ P))) ∧
      Module.finrank ℚ_[p] (continuousCohomology (2 + 2) (TopRep.res w (ratTwistRep p χ 2))) = 1 ∧
      Function.Injective (((dotPairing p s χ P).res w).cup 2 2) := by
  classical
  clear hχw
  let I := Gamma ρ ⧸ P
  let g := (AbelianSplitting.toGammaHom ρ s).comp w
  let _ : MulAction Q I := MulAction.compHom I g
  let _ : Fintype I := Fintype.ofFinite I
  let X := TopRep.res w (ratTwistRep p χ 1)
  let Y := TopRep.res w (ratPermRep p s χ P)
  let Z := TopRep.res w (ratTwistRep p χ 2)
  let W := TopRep.res w (twistRep (((ratChar p χ) ^ 2).comp (OuterPullback.proj ρ))
    (TopRep.res (AbelianSplitting.toGammaHom ρ s)
      (TopRep.of (ContRepresentation.ofMonoidHom (ratPermAction p P)))))
  let d : OrbitShapiro.Coordinates Q I X Y :=
    { e := ContinuousLinearEquiv.refl ℚ_[p] (I → ℚ_[p])
      comm := fun q i y ↦ by
        change ((ratChar p χ (OuterPullback.proj ρ (w q)) : ℚ_[p]ˣ) : ℚ_[p]) •
          (y ((g q)⁻¹ • (g q • i))) =
            (((ratChar p χ ^ 1) (OuterPullback.proj ρ (w q)) : ℚ_[p]ˣ) : ℚ_[p]) • (y i)
        rw [inv_smul_smul, pow_one] }
  let e : OrbitShapiro.Coordinates Q I Z W :=
    { e := ContinuousLinearEquiv.refl ℚ_[p] (I → ℚ_[p])
      comm := fun q i y ↦ by
        change (((ratChar p χ ^ 2) (OuterPullback.proj ρ (w q)) : ℚ_[p]ˣ) : ℚ_[p]) •
          (y ((g q)⁻¹ • (g q • i))) =
            (((ratChar p χ ^ 2) (OuterPullback.proj ρ (w q)) : ℚ_[p]ˣ) : ℚ_[p]) • (y i)
        rw [inv_smul_smul] }
  exact OrbitShapiro.perfect d e ((mulPairing (ρ := ρ) p χ).res w)
    ((dotPairing p s χ P).res w) (fun _ _ ↦ rfl) hw hPD

end Rep

/-- A bilinear map `B : V × V → L` into a line, on a finite dimensional space, with zero left
kernel also has zero right kernel. -/
theorem LinearMap.flip_injective_of_finrank_eq_one {R V L : Type*} [Field R] [AddCommGroup V]
    [Module R V] [FiniteDimensional R V] [AddCommGroup L] [Module R L]
    (hL : Module.finrank R L = 1) {B : V →ₗ[R] V →ₗ[R] L} (hB : Function.Injective B) :
    Function.Injective B.flip := by
  have : FiniteDimensional R L := Module.finite_of_finrank_eq_succ hL
  let e : L ≃ₗ[R] R := LinearEquiv.ofFinrankEq L R (by simp [hL])
  let B' : V →ₗ[R] V →ₗ[R] R := B.compr₂ e.toLinearMap
  have hB' : Function.Injective B' := by
    refine (injective_iff_map_eq_zero B').mpr fun x hx ↦ (injective_iff_map_eq_zero B).mp hB x ?_
    ext y
    simpa [B'] using LinearMap.congr_fun hx y
  have hsurj : Function.Surjective B' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := R) (V := V)).symm).mp hB'
  have hflip : Function.Injective B'.flip := LinearMap.flip_injective_iff₁.mpr hsurj
  refine (injective_iff_map_eq_zero B.flip).mpr fun y hy ↦
    (injective_iff_map_eq_zero B'.flip).mp hflip y ?_
  ext x
  simpa [B'] using LinearMap.congr_fun hy x

section Perfect

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F] [CharZero F]
  (p : ℕ) [Fact p.Prime]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (π : GK K F →* G)
  (ℓ : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [Algebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k]
  [Algebra K k] (ι : Kbar K F →ₐ[K] AlgebraicClosure k)

/-- The local outer action `G_k → G_K → G → Out(Δ)` along the decomposition map of `ι`. -/
abbrev localOuter : Field.absoluteGaloisGroup k →* ContinuousOut (GeomProP K F p) :=
  ρ.comp (π.comp (Standard.decompHom ι).toMonoidHom)

/-- The map `Π_v → Π` of the local group into the global one. -/
abbrev localToGlobal : OuterPullback (localOuter p π k ι (ρ := ρ)) →* OuterPullback ρ :=
  OuterPullback.comap ρ (π.comp (Standard.decompHom ι).toMonoidHom)

omit [NumberField K] [CharZero F] in
/-- `Δ_X` is topologically finitely generated (SGA 1, through
`Standard.exists_finite_topologicalClosure_closure_eq_ker`). -/
theorem isTopologicallyFinitelyGenerated_ker_pi1Res [CharZero K] (hF : IsCurveFunctionField K F) :
    IsTopologicallyFinitelyGenerated (pi1Res K F).ker := by
  obtain ⟨S, hS, hSΔ⟩ := Standard.exists_finite_topologicalClosure_closure_eq_ker hF
  have hSker : S ⊆ (pi1Res K F).ker := fun x hx ↦
    hSΔ ▸ Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  refine (hS.preimage Subtype.val_injective.injOn).isTopologicallyFinitelyGenerated ?_
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have himage : Subtype.val '' (Subtype.val ⁻¹' S : Set (pi1Res K F).ker) = S := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.mpr hSker]
  have hmap : ((Subgroup.closure (Subtype.val ⁻¹' S : Set (pi1Res K F).ker)).map
      (pi1Res K F).ker.subtype : Set (Pi1 K F)) = Subgroup.closure S := by
    rw [MonoidHom.map_closure, Subgroup.coe_subtype, himage]
  change x ∈ closure (Subgroup.closure (Subtype.val ⁻¹' S : Set (pi1Res K F).ker) :
    Set (pi1Res K F).ker)
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  have h2 : Subtype.val '' (Subgroup.closure (Subtype.val ⁻¹' S : Set (pi1Res K F).ker) :
      Set (pi1Res K F).ker) = (Subgroup.closure S : Set (Pi1 K F)) := by
    rw [← hmap, Subgroup.coe_map]
    rfl
  have hx : (x : Pi1 K F) ∈ closure (Subgroup.closure S : Set (Pi1 K F)) := by
    rw [← Subgroup.topologicalClosure_coe, hSΔ]
    exact x.2
  convert hx using 2

omit [Fact p.Prime] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The local outer action `G_k → Out(Δ)` is continuous: the outer action of `G_K` is, since
`π₁(X) → G_K` is a quotient map, and so is the decomposition map. -/
theorem continuous_localOuter (hF : IsCurveFunctionField K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p) :
    Continuous (localOuter p π k ι (ρ := ρ)) := by
  have h1 : Continuous (ρ.comp π) := by
    refine (isQuotientMap_pi1Res hF).continuous_iff.mpr ?_
    have : Continuous (ρ.comp (π.comp (pi1Res K F))) := hπ ▸ continuous_outerPi1 K F p
    exact this
  exact h1.comp (Standard.decompHom ι).continuous

omit [Fact p.Prime] [TopologicalSpace G] [IsTopologicalGroup G] in
include ℓ in
/-- **`Π_v` is topologically finitely generated** (draft §5, splitglobal.tex l.104–105 and
l.288–295). The image of `Δ` is the kernel of the surjection `Π_v → G_k`
(`OuterPullback.ker_proj`, `OuterPullback.proj_surjective`), and both groups are topologically
finitely generated: `Δ` by `isTopologicallyFinitelyGenerated_geomProP` and
`isTopologicallyFinitelyGenerated_ker_pi1Res`, and `G_k`, for `k` finite over `ℚ_ℓ`, by
`Standard.isTopologicallyFinitelyGenerated_absoluteGaloisGroup` (J. Neukirch, A. Schmidt,
K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Theorem 7.4.1, for every `ℓ`; for `ℓ ≠ 2`
also U. Jannsen and K. Wingberg, Invent. Math. 70 (1982), 71–98). Lifts of generators of `G_k`
together with the images of generators of `Δ` generate a dense subgroup of `Π_v`: its closure is
compact, so it maps onto `G_k`, and it contains the image of `Δ`
(`isTopologicallyFinitelyGenerated_of_ker`). -/
theorem isTopologicallyFinitelyGenerated_localGroup (hF : IsCurveFunctionField K F)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p) :
    IsTopologicallyFinitelyGenerated (OuterPullback (localOuter p π k ι (ρ := ρ))) := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] k).injective
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have hD := isTopologicallyFinitelyGenerated_geomProP K F p
    (isTopologicallyFinitelyGenerated_ker_pi1Res hF)
  have := OuterPullback.compactSpace _ hD (continuous_localOuter p π k ι hF hπ)
  refine isTopologicallyFinitelyGenerated_of_ker (OuterPullback.continuous_proj _)
    (OuterPullback.proj_surjective _)
    (Standard.isTopologicallyFinitelyGenerated_absoluteGaloisGroup ℓ k) ?_
  rw [OuterPullback.ker_proj]
  exact isTopologicallyFinitelyGenerated_range hD (OuterPullback.continuous_incl _)

include ℓ in
/-- **Duality in the middle degree on the open subgroups of `Π_v`** (draft §5, splitglobal.tex
l.337–346, "in each summand the two outside graded pieces are one-dimensional and pair
perfectly"). Let `U` be an open subgroup of the local group `Π_v` of `localPairing_perfect`, with
image `G_L` in `G_k` for a finite extension `L` of `k`. Then `H²(U, ℚ_p(1))` is finite
dimensional, `H⁴(U, ℚ_p(2))` is a line, and the cup product
`H²(U, ℚ_p(1)) × H²(U, ℚ_p(1)) → H⁴(U, ℚ_p(2))` has zero left kernel.

`U ∩ Δ` is open in the pro-`p` surface group `Δ`, so it is the geometric pro-`p` fundamental group
of a curve `C` over `L` (a cover of `X_L`), of genus at least `g ≥ 2`, with Jacobian `J`. Its
cohomology with `ℚ_p(1)` is `ℚ_p(1)`, `V_p J` and `ℚ_p` in degrees `0, 1, 2` (geometric trace and
Weil pairing). Hochschild–Serre along `U → G_L`, with `cd_p G_L = 2`: `H⁴(U, ℚ_p(2))` is
`H²(L, ℚ_p(1)) ≅ ℚ_p` (local invariant), and `H²(U, ℚ_p(1))` has the graded pieces
`H²(L, ℚ_p(1))`, `H¹(L, V_p J)` and `H⁰(L, ℚ_p)`, because `H⁰(L, V_p J) = 0` (local torsion is
finite) and `H²(L, V_p J) = 0` (by duality). The outer pieces are lines in perfect duality, and the
middle piece carries the local Tate pairing, perfect through the canonical polarization
(J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Cor. I.2.3; NSW, Theorem 7.2.6).

The splitting `s` is in the hypotheses only to exclude genus one: then `Δ ≅ ℤ_p²` is abelian,
`Π_v ≅ G_k` and `H⁴(U, ℚ_p(2)) = 0`, and no abelian splitting exists, as it would restrict to the
abelianization on the trivial image of `Δ` in `Π`. Needs further decomposition. -/
theorem localPD_of_isOpen (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (hρ : Continuous ρ) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hs : Nonempty (AbelianSplitting ρ))
    (U : Subgroup (OuterPullback (localOuter p π k ι (ρ := ρ))))
    (hU : IsOpen (U : Set (OuterPullback (localOuter p π k ι (ρ := ρ))))) :
    let w := (localToGlobal (ρ := ρ) p π k ι).comp U.subtype
    FiniteDimensional ℚ_[p] (continuousCohomology 2 (TopRep.res w (ratTwistRep p χ 1))) ∧
      Module.finrank ℚ_[p] (continuousCohomology (2 + 2) (TopRep.res w (ratTwistRep p χ 2))) = 1 ∧
      Function.Injective (((mulPairing (ρ := ρ) p χ).res w).cup 2 2) := by
  intro w
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] k).injective
  have hD := isTopologicallyFinitelyGenerated_geomProP K F p
    (isTopologicallyFinitelyGenerated_ker_pi1Res hF)
  have := OuterPullback.compactSpace (localOuter p π k ι (ρ := ρ)) hD
    (continuous_localOuter p π k ι hF hπ)
  let φ := (ratChar p χ).comp (π.comp (Standard.decompHom ι).toMonoidHom)
  have hφ (σ : Field.absoluteGaloisGroup k) : (φ σ : ℚ_[p]) = ((cyclotomicCharacter (Kbar K F) p
      (Standard.decompHom ι σ).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) := by
    rw [← hcyc]
    rfl
  exact twistOpen_pd p π k ι φ ℓ hF (two_le_genus_of_abelianSplitting p hF hg hs.some) hρ hπ hφ
    U hU

include ℓ in
/-- **The local pairing in the regular representation is perfect** (draft §5, splitglobal.tex
l.328–346). Let `F/K` be the function field of a curve of genus `g ≥ 1` over a number field, and
`ρ : G → Out(Δ)` an outer action on `Δ = GeomProP K F p` through which the outer action of
`π₁(X)` descends along `π : G_K → G`, with `χ ∘ π` the cyclotomic character. Let `k` be a finite
extension of `ℚ_ℓ` over `K`, `ι : K̄ → k̄` an embedding, `Π_v → Π` the pullback along the
decomposition map, and `P ≤ Γ` an open subgroup of finite index. With coefficients `ℚ_p[Γ/P](1)`
restricted to `Π_v`:
* `H²(Π_v, ℚ_p[Γ/P](1))` is finite dimensional;
* `H⁴(Π_v, ℚ_p(2))` is one dimensional (geometric trace followed by the local invariant);
* the cup product `H² × H² → H⁴` of the dot product has zero left and right kernels.

Proof sketch (l.331–346). By Shapiro, the pairing is the sum of the pairings on
`H²(Π_w, ℚ_p(1))` for the open subgroups `Π_w` of `Π_v` given by the double cosets
`Π_v \ Π / s⁻¹ P`. Each `Π_w` is the group of a curve `C_w` over a finite extension `L_w` of `k`.
Its Hochschild–Serre filtration has graded pieces `H²(L_w, ℚ_p(1))`, `H¹(L_w, V_pJ_{C_w})` and
`H⁰(L_w, ℚ_p)`. The outer pieces are lines in perfect duality. The middle piece carries the
local Tate pairing, which is perfect through the polarization. `H⁰(L_w, V_pJ) = 0`, since local
torsion is finite, and `H²(L_w, V_pJ) = 0` by duality, so no differential affects the outer
pieces. -/
theorem localPairing_perfect (hF : IsCurveFunctionField K F) (hg : 1 ≤ genus K F)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (P : Subgroup (Gamma ρ)) (hP : IsOpen (P : Set (Gamma ρ))) [Finite (Gamma ρ ⧸ P)] :
    let v := localToGlobal (ρ := ρ) p π k ι
    FiniteDimensional ℚ_[p] (continuousCohomology 2 (TopRep.res v (ratPermRep p s χ P))) ∧
      Module.finrank ℚ_[p] (continuousCohomology (2 + 2) (TopRep.res v (ratTwistRep p χ 2))) = 1 ∧
      Function.Injective (((dotPairing p s χ P).res v).cup 2 2) ∧
      Function.Injective (((dotPairing p s χ P).res v).cup 2 2).flip := by
  intro v
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] k).injective
  have : CompactSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (CompactSpace Gal(AlgebraicClosure k/k))
  have : T2Space (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (T2Space Gal(AlgebraicClosure k/k))
  have : TotallyDisconnectedSpace (Field.absoluteGaloisGroup k) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(AlgebraicClosure k/k))
  have hD := isTopologicallyFinitelyGenerated_geomProP K F p
    (isTopologicallyFinitelyGenerated_ker_pi1Res hF)
  have hloc := continuous_localOuter p π k ι hF hπ
  have := OuterPullback.compactSpace (localOuter p π k ι (ρ := ρ)) hD hloc
  have := OuterPullback.t2Space (localOuter p π k ι (ρ := ρ)) hD
  have := OuterPullback.totallyDisconnectedSpace (localOuter p π k ι (ρ := ρ)) hD
  have htfg := isTopologicallyFinitelyGenerated_localGroup p π ℓ k ι hF hπ
  have hw (x : Gamma ρ ⧸ P) : IsOpen (((MulAction.stabilizer (Gamma ρ) x).comap
      ((AbelianSplitting.toGammaHom ρ s).comp v) : Subgroup _) :
        Set (OuterPullback (localOuter p π k ι (ρ := ρ)))) := by
    have : Finite (Gamma ρ ⧸ MulAction.stabilizer (Gamma ρ) x) :=
      Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer (Gamma ρ) x)
    have : (MulAction.stabilizer (Gamma ρ) x).FiniteIndex :=
      Subgroup.finiteIndex_of_finite_quotient
    exact Standard.isOpen_of_finiteIndex htfg _
  have hχv : Continuous fun q ↦ ((ratChar p χ (OuterPullback.proj ρ (v q)) : ℚ_[p]ˣ) : ℚ_[p]) := by
    have hc : Continuous fun g : GK K F ↦
        ((cyclotomicCharacter (Kbar K F) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) :=
      Units.continuous_val.comp (cyclotomicCharacter.continuous p K (Kbar K F))
    have heq : (fun q ↦ ((ratChar p χ (OuterPullback.proj ρ (v q)) : ℚ_[p]ˣ) : ℚ_[p])) =
        fun q ↦ (((cyclotomicCharacter (Kbar K F) p (Standard.decompHom ι
          (OuterPullback.proj _ q)).toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) := by
      funext q
      rw [← hcyc]
      rfl
    rw [heq]
    exact continuous_subtype_val.comp (hc.comp ((Standard.decompHom ι).continuous.comp
      (OuterPullback.continuous_proj _)))
  obtain ⟨hA, hB, hC⟩ := dotPairing_res_perfect_of_forall_isOpen p s χ P v hχv hw
    fun U hU ↦ localPD_of_isOpen p χ π ℓ k ι hF hg hρ hπ hcyc ⟨s⟩ U hU
  exact ⟨hA, hB, hC, LinearMap.flip_injective_of_finrank_eq_one hB hC⟩

end Perfect

end SectionConjecture

end
