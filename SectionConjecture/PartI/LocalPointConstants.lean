import SectionConjecture.PartI.AbelGraph
import SectionConjecture.PartI.MarkedComparison
import SectionConjecture.PartI.LocalTower

/-!
# Comparing two local points over a constant extension

For draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.163–168: "This gives a point over that
completion of `F`, with the indicated section after restriction. Equality of local sections
descends by the same centralizer argument"). Two residue maps on valuation subrings of `Ω_F` with
the same geometrically abelian sections agree on `F`, by the injectivity of the local Kummer map
and of a based Abel map. A based Abel map needs a rational point, so we pass to a constant
extension (`MarkedConstantExtension`) over which the curve has one, as
`markedResidueGraphs_eq_of_constants` does.

* `eq_of_mod_commutator_of_isRational`: the comparison when the curve has a rational place, over
  a local field `C` all of whose absolute Galois group acts through decomposition elements;
* `MarkedConstantExtension.mem_closure_commutator_of_ι_mem`: membership in `closure ⁅Δ, Δ⁆` can be
  tested after the comparison `ι` of the fundamental groups;
* `MarkedConstantExtension.exists_pullback_of_residue`: a residue map with maximal domain pulls
  back to the constant extension, together with its decomposition elements.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain _root_.ValuationSubring
open scoped _root_.NumberField Pointwise

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra

/-- **Two local points with the same section are equal, given a rational place** (draft
Lemma 8.2, `lem:graph`, cutjoint.tex l.163–168; the argument of
`markedResidueGraphs_eq_of_constants`). Let `F/K` be a curve function field of positive genus with
a `K`-rational place, and `C` a field over `K` with a proper ultrametric norm. Let `r` on `W` and
`s` on `Z` be residue maps, with maximal domains, from valuation subrings of `Ω_F` containing `K̄`
to `C̄`, agreeing on `K̄`. Suppose that for every `g ∈ G_C` some elements `σ`, `τ` of the
decomposition groups of `W` and `Z` act through `r` and `s` as `g` does and agree in `π₁` modulo
`closure ⁅Δ, Δ⁆`. Then `r` and `s` agree on `F`.

Proof: the generic value of the Abel map based at the rational place has the same reductions
along `r` and `s` (`PointKummer.eq_reduce_of_mod_commutator`), as `J(C)` has no nonzero element
divisible by every integer (`AV.Local.eq_zero_of_forall_nsmul_local`). These reductions determine
the residue maps on `F` (`exists_abel_graph`). -/
theorem eq_of_mod_commutator_of_isRational {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (hF : IsCurveFunctionField K F) (hg : genus K F ≠ 0) {P : Place K F}
    (hP : P.IsRational) {C : Type} [NormedField C] [IsUltrametricDist C] [ProperSpace C]
    [Algebra K C] {W Z : ValuationSubring (Ω F)} [Algebra K W] [IsScalarTower K W (Ω F)]
    [Algebra K Z] [IsScalarTower K Z (Ω F)]
    (r : W →ₐ[K] AlgebraicClosure C) (s : Z →ₐ[K] AlgebraicClosure C)
    (cW : Kbar K F →ₐ[K] W) (cZ : Kbar K F →ₐ[K] Z)
    (hcW : ∀ x, (cW x : Ω F) = x) (hcZ : ∀ x, (cZ x : Ω F) = x)
    (hconst : ∀ x, r (cW x) = s (cZ x))
    (hmaxW : ∀ z : W, r z ≠ 0 → (z : Ω F)⁻¹ ∈ W)
    (hmaxZ : ∀ z : Z, s z ≠ 0 → (z : Ω F)⁻¹ ∈ Z)
    (heq : ∀ g : SAV.GK C, ∃ (σ : decompositionSubgroup F W) (τ : decompositionSubgroup F Z),
      ((σ.val * τ.val⁻¹ : Gal(Ω F / F)) : Pi1 K F) ∈
        (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ∧
      (∀ z : W, r (σ • z) = g (r z)) ∧ ∀ z : Z, s (τ • z) = g (s z))
    (y : F) (hyW : algebraMap F (Ω F) y ∈ W) :
    ∃ hyZ : algebraMap F (Ω F) y ∈ Z, r ⟨_, hyW⟩ = s ⟨_, hyZ⟩ := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨A, a, hA⟩ := exists_abel_graph hF hg hP
  have hred := PointKummer.eq_reduce_of_mod_commutator A a r s cW cZ hcW hcZ hconst
    (pi1Res K F).ker (fun _ h ↦ h) heq (AV.Local.eq_zero_of_forall_nsmul_local (G := A))
  obtain ⟨hyZ, h⟩ := ((hA W Z _ r s hmaxW hmaxZ).mp hred y (r ⟨_, hyW⟩)).mp ⟨hyW, rfl⟩
  exact ⟨hyZ, h.symm⟩

section Extension

variable {K F L : Type} [Field K] [Field F] [Algebra K F] [Field L] [NumberField K]
  [NumberField L] {i : L →+* Kbar K F} (B : MarkedConstantExtension i)

/-- **`closure ⁅Δ, Δ⁆` over a constant extension** (draft Lemma 8.2, `lem:graph`, cutjoint.tex
l.163–168; extending the constants does not change the geometric fundamental group). An element
of the arithmetic fundamental group of the constant extension lies in the closed commutator
subgroup of the geometric kernel if its image under the comparison `ι` does. As in
`MarkedConstantExtension.exists_restricted_conjugate`: `ι` maps the geometric kernels onto each
other, and it is a closed embedding. -/
theorem MarkedConstantExtension.mem_closure_commutator_of_ι_mem {x : Pi1 L B.fieldType}
    (hx : B.ι x ∈ (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    x ∈ (⁅(pi1Res L B.fieldType).ker, (pi1Res L B.fieldType).ker⁆ :
      Subgroup (Pi1 L B.fieldType)).topologicalClosure := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero B.fieldType :=
    charZero_of_injective_algebraMap (algebraMap L B.fieldType).injective
  have : IsClosed (inertiaKernel K F : Set Gal(Ω F / F)) := Subgroup.isClosed_topologicalClosure _
  let D := (pi1Res L B.fieldType).ker
  let H := (⁅D, D⁆ : Subgroup (Pi1 L B.fieldType))
  have hmap : H.map B.ι.toMonoidHom = ⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ := by
    rw [show H = ⁅D, D⁆ from rfl, Subgroup.map_commutator, B.ι_geometric]
  have hx' : B.ι x ∈ closure (B.ι '' (H : Set (Pi1 L B.fieldType))) := by
    change B.ι x ∈ (H.map B.ι.toMonoidHom).topologicalClosure
    rw [hmap]
    exact hx
  obtain ⟨y, hy, hxy⟩ := B.ι.continuous.isClosedMap.closure_image_subset
    (H : Set (Pi1 L B.fieldType)) hx'
  change x ∈ H.topologicalClosure
  exact B.ι_injective hxy ▸ hy

omit [NumberField K] [NumberField L] in
/-- **A residue map pulls back to a constant extension** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.163–168; `MarkedConstantExtension.exists_pullback_residue` for any residue map).
Let `r` be a residue map with maximal domain from a valuation subring `W` of `Ω_F` containing `K̄`
to a field `R` over `L`, equal to the algebra map on the image of `L` in `K̄`. Let
`e : Ω_F ≃ Ω_{F_L}` be the comparison of the constant extension. Then `r ∘ e⁻¹`, on `e(W)`, is an
`L`-algebra map with maximal domain. An element `τ` of `Gal(Ω_{F_L}/F_L)` that restricts to a
decomposition element `u` of `W` lies in the decomposition group of `e(W)`, and acts through
`r ∘ e⁻¹` as `u` acts through `r`. -/
theorem MarkedConstantExtension.exists_pullback_of_residue {W : ValuationSubring (Ω F)}
    {R : Type} [Field R] [Algebra L R] (r : W →+* R) (hW : ∀ x : Kbar K F, (x : Ω F) ∈ W)
    (hr : ∀ a : L, r ⟨_, hW (i a)⟩ = algebraMap L R a)
    (hmax : ∀ z : W, r z ≠ 0 → (z : Ω F)⁻¹ ∈ W) :
    ∃ (_ : Algebra L (W.comap B.e.symm.toRingHom))
      (_ : IsScalarTower L (W.comap B.e.symm.toRingHom) (Ω B.fieldType))
      (r' : W.comap B.e.symm.toRingHom →ₐ[L] R)
      (c' : Kbar L B.fieldType →ₐ[L] W.comap B.e.symm.toRingHom),
      (∀ z, r' z ≠ 0 → (z : Ω B.fieldType)⁻¹ ∈ W.comap B.e.symm.toRingHom) ∧
      (∀ x, (c' x : Ω B.fieldType) = x) ∧
      (∀ z, r' z = r ⟨B.e.symm z, z.property⟩) ∧
      ∀ (u : decompositionSubgroup F W) (τ : Gal(Ω B.fieldType / B.fieldType)),
        B.j τ = u.val → ∃ hτ : τ ∈ decompositionSubgroup B.fieldType (W.comap B.e.symm.toRingHom),
          ∀ z, r' ((⟨τ, hτ⟩ : decompositionSubgroup B.fieldType _) • z) =
            r (u • ⟨B.e.symm z, z.property⟩) := by
  let W' := W.comap B.e.symm.toRingHom
  have hconst (x : Kbar L B.fieldType) : (x : Ω B.fieldType) ∈ W' := by
    change B.e.symm (x : Ω B.fieldType) ∈ W
    obtain ⟨y, rfl⟩ := B.w.surjective x
    rw [← B.e_constants, B.e.symm_apply_apply]
    exact hW y
  have hbase (a : L) : algebraMap L (Ω B.fieldType) a ∈ W' :=
    hconst (algebraMap L (Kbar L B.fieldType) a)
  let alg : Algebra L W' :=
    ((algebraMap L (Ω B.fieldType)).codRestrict W'.toSubring hbase).toAlgebra
  let tower : IsScalarTower L W' (Ω B.fieldType) := .of_algebraMap_eq fun _ ↦ rfl
  let c' : Kbar L B.fieldType →ₐ[L] W' :=
    ⟨(Kbar L B.fieldType).val.toRingHom.codRestrict W'.toSubring hconst, fun _ ↦ Subtype.ext rfl⟩
  let lift : W' →+* W := (B.e.symm.toRingHom.comp W'.subtype).codRestrict W.toSubring
    fun z ↦ z.property
  have hlift (a : L) : lift (algebraMap L W' a) = ⟨_, hW (i a)⟩ := Subtype.ext (by
    change B.e.symm (algebraMap L (Ω B.fieldType) a) = (i a : Ω F)
    rw [IsScalarTower.algebraMap_apply L (Kbar L B.fieldType) (Ω B.fieldType), ← B.w_base]
    change B.e.symm ((B.w (i a) : Kbar L B.fieldType) : Ω B.fieldType) = _
    rw [← B.e_constants, B.e.symm_apply_apply])
  let r' : W' →ₐ[L] R := ⟨r.comp lift, fun a ↦ by
    change r (lift (algebraMap L W' a)) = _
    rw [hlift, hr]⟩
  refine ⟨alg, tower, r', c', ?_, fun _ ↦ rfl, fun _ ↦ rfl, ?_⟩
  · intro z hz
    change B.e.symm ((z : Ω B.fieldType)⁻¹) ∈ W
    rw [map_inv₀]
    exact hmax (lift z) hz
  · intro u τ hτ
    have hequiv (x : Ω B.fieldType) : B.e.symm (τ x) = u.val (B.e.symm x) := by
      apply B.e.injective
      rw [B.e.apply_symm_apply, ← hτ, B.j_apply, B.e.apply_symm_apply]
    have hstabW : u.val • W = W := MulAction.mem_stabilizer_iff.mp u.property
    have hpres (x : Ω B.fieldType) : τ x ∈ W' ↔ x ∈ W' := by
      change B.e.symm (τ x) ∈ W ↔ B.e.symm x ∈ W
      rw [hequiv]
      simpa only [hstabW, AlgEquiv.smul_def] using
        (smul_mem_pointwise_smul_iff (g := u.val) (x := B.e.symm x) (S := W))
    have hstab : τ ∈ decompositionSubgroup B.fieldType W' := by
      apply MulAction.mem_stabilizer_iff.mpr
      ext x
      rw [mem_pointwise_smul_iff_inv_smul_mem]
      change (τ⁻¹ : Gal(Ω B.fieldType / B.fieldType)) x ∈ W' ↔ x ∈ W'
      simpa only [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] using (hpres (τ⁻¹ x)).symm
    refine ⟨hstab, fun z ↦ ?_⟩
    change r (lift (_ • z)) = r (u • lift z)
    exact congrArg r (Subtype.ext (hequiv (z : Ω B.fieldType)))

end Extension

end SectionConjecture.PartI
