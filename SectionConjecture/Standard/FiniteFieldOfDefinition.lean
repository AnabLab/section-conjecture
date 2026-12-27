import SectionConjecture.Standard.PadicValuationRing
import SectionConjecture.Standard.SplitPlace
import SectionConjecture.Standard.StrictInertia
import SectionConjecture.PartI.MetroLevels
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-!
# Points over `F̄_p` of schemes of finite type over `O_k` have finite fields of definition

Let `k/ℚ_p` be finite and `X` locally of finite type over `O_k`. A point `a` of `X` with values in
the residue field `κ = F̄_p` of `ℂ_p` has a field of definition `a.evalField ⊆ κ` (openai/math's
`AlgebraicGeometry.Scheme.pt.evalField`, the image of the residue field at its support; `a` comes
from a point over a subfield `F` exactly when `F` contains it, by
`AlgebraicGeometry.Scheme.pt.exists_map_field_iff`). That field is finite.

Searched Mathlib and openai/math (`OAI/NumberTheory/Transcendence/Geo/Point/`): openai/math has
the field of definition and its criterion, but no finiteness statement for it, and Mathlib has no
finiteness of residue fields at closed points of schemes of finite type.
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry IsLocalRing
open scoped IntermediateField

/-- Every homomorphism from the integers of a finite p-adic field to a ring of
characteristic p has finite image, since it factors through reduction modulo p. -/
theorem finite_range_placeSubring (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
    {κ : Type} [Field κ] [CharP κ p]
    (g : placeSubring p (algebraMap k ℂ_[p]) →+* κ) : (Set.range g).Finite := by
  let V := placeSubring p (algebraMap k ℂ_[p])
  let : Algebra ℤ_[p] k := ((algebraMap ℚ_[p] k).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hV (z : ℚ_[p]) : algebraMap ℚ_[p] k z ∈ V ↔ ‖z‖ ≤ 1 := by
    rw [mem_placeSubring_iff, ← IsScalarTower.algebraMap_apply, norm_algebraMap_padic]
  have hVS : V.toSubring = (integralClosure ℤ_[p] k).toSubring := by
    ext z
    exact mem_iff_isIntegral k V hV z
  let e : V ≃+* integralClosure ℤ_[p] k := RingEquiv.subringCongr hVS
  have hcard : Nat.card (V ⧸ Ideal.span {(p : V)}) = p ^ Module.finrank ℚ_[p] k := by
    rw [← natCard_quotient_integralClosure k]
    refine Nat.card_congr (Ideal.quotientEquiv _ _ e ?_).toEquiv
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have : Finite (V ⧸ Ideal.span {(p : V)}) :=
    Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let h := Ideal.Quotient.lift (Ideal.span {(p : V)}) g (by
    change Ideal.span {(p : V)} ≤ RingHom.ker g
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_natCast,
      CharP.cast_eq_zero])
  refine (Set.finite_range h).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨Ideal.Quotient.mk _ x, rfl⟩

/-- Every residue class in the completed algebraic closure has a representative in
a finite extension of the p-adics, so is algebraic over the prime field. -/
theorem isAlgebraic_padicComplexResidue (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) (ResidueField (PadicComplexInt p))] :
    Algebra.IsAlgebraic (ZMod p) (ResidueField (PadicComplexInt p)) := by
  have : CharP (ResidueField (PadicComplexInt p)) p := MetroLevels.charP_residueField
  constructor
  intro x
  obtain ⟨z, rfl⟩ := residue_surjective x
  have hd : DenseRange (algebraMap (PadicAlgCl p) ℂ_[p]) := UniformSpace.Completion.denseRange_coe
  obtain ⟨y, hy⟩ := hd.exists_dist_lt (z : ℂ_[p]) zero_lt_one
  let t := algebraMap (PadicAlgCl p) ℂ_[p] y
  have hzt : ‖(z : ℂ_[p]) - t‖ < 1 := by rwa [dist_eq_norm] at hy
  have ht : t ∈ PadicComplexInt p := by
    rw [mem_padicComplexInt_iff, ← sub_add_cancel t (z : ℂ_[p])]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (by rw [norm_sub_rev]; exact hzt.le) (MetroLevels.norm_coe_le_one z))
  have ha : IsAlgebraic ℚ_[p] t :=
    IsAlgebraic.algebraMap (S := PadicAlgCl p) (Algebra.IsAlgebraic.isAlgebraic y)
  let L := ℚ_[p]⟮t⟯
  have : FiniteDimensional ℚ_[p] L := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  let V := placeSubring p (algebraMap L ℂ_[p])
  let g : V →+* ResidueField (PadicComplexInt p) :=
    (residue _).comp (valuationSubringComapHom (algebraMap L ℂ_[p]) (PadicComplexInt p))
  let B : Subalgebra (ZMod p) (ResidueField (PadicComplexInt p)) :=
    { g.range with
      algebraMap_mem' := fun a ↦ ⟨a.val, by rw [map_natCast, ← map_natCast
        (algebraMap (ZMod p) (ResidueField (PadicComplexInt p))), ZMod.natCast_zmod_val]⟩ }
  have : Finite B := (finite_range_placeSubring p (k := L) g).to_subtype
  have : Module.Finite (ZMod p) B := Module.Finite.of_finite
  have hx : residue _ z ∈ B := by
    refine ⟨⟨⟨t, IntermediateField.mem_adjoin_simple_self _ _⟩, ht⟩, ?_⟩
    change residue _ (⟨t, ht⟩ : PadicComplexInt p) = residue _ z
    rw [eq_comm, ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, MetroLevels.mem_maximalIdeal_iff]
    exact hzt
  exact IsAlgebraic.algHom B.val (IsAlgebraic.of_finite (ZMod p) (⟨_, hx⟩ : B))

/-- A finite-type algebra evaluated in an algebraic extension of a finite field
generates a finite field if the image of the base ring is finite. -/
theorem finite_closure_range_of_finiteType {p : ℕ} [Fact p.Prime] {R S κ : Type}
    [CommRing R] [CommRing S] [Field κ] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] (φ : R →+* S) (hφ : φ.FiniteType)
    (g : S →+* κ) (hg : (Set.range (g.comp φ)).Finite) :
    Finite (Subfield.closure (Set.range g)) := by
  let : Algebra R S := φ.toAlgebra
  obtain ⟨s, hs⟩ := (show Algebra.FiniteType R S from hφ).out
  let T := g '' (s : Set S) ∪ Set.range (g.comp φ)
  have : Finite T := ((s.finite_toSet.image g).union hg).to_subtype
  let K := IntermediateField.adjoin (ZMod p) T
  have : FiniteDimensional (ZMod p) K := IntermediateField.finiteDimensional_adjoin
    fun x _ ↦ (Algebra.IsAlgebraic.isAlgebraic (R := ZMod p) x).isIntegral
  have : Finite K := Module.finite_of_finite (ZMod p)
  let A : Subalgebra R S :=
    { K.toSubfield.toSubring.comap g with
      algebraMap_mem' := fun r ↦ IntermediateField.subset_adjoin (ZMod p) T
        (Set.mem_union_right _ ⟨r, rfl⟩) }
  have hA : ⊤ ≤ A := by
    rw [← hs]
    exact Algebra.adjoin_le fun x hx ↦ IntermediateField.subset_adjoin (ZMod p) T
      (Set.mem_union_left _ (Set.mem_image_of_mem g hx))
  have hle : Subfield.closure (Set.range g) ≤ K.toSubfield := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨x, rfl⟩
    exact hA (Algebra.mem_top (x := x))
  exact Finite.of_injective (Subfield.inclusion hle) (Subfield.inclusion hle).injective

/-- **Standard result.** Let `k/ℚ_p` be finite, `X` a scheme locally of finite type over `O_k`
and `a` a point of `X` with values in the residue field `κ = F̄_p` of `ℂ_p`. Then the field of
definition of `a` (the image in `κ` of the residue field of `X` at the support `x` of `a`) is
finite.

Let `s ∈ Spec O_k` be the image of `x`. Since `κ(s)` embeds into `κ`, of characteristic `p`, `s`
is the closed point and `κ(s) = F_k` is finite. As `X → Spec O_k` is locally of finite type,
`κ(x)` is a finitely generated field extension of `κ(s)` (Hilbert's Nullstellensatz, Stacks
Project, Tag 00FV, Theorem 10.34.1), and it is algebraic, since it embeds into `κ`. So `x` is a
closed point of its fibre and `κ(x)/κ(s)` is finite (Stacks Project, Tag 01TF, Lemma 29.21.3). -/
theorem finite_evalField (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of (placeSubring p (algebraMap k ℂ_[p]))))
    [LocallyOfFiniteType f] (a : X.pt (IsLocalRing.ResidueField (PadicComplexInt p))) :
    Finite a.evalField := by
  have : CharP (ResidueField (PadicComplexInt p)) p := MetroLevels.charP_residueField
  let : Algebra (ZMod p) (ResidueField (PadicComplexInt p)) :=
    (ZMod.castHom (dvd_refl p) _).toAlgebra
  have := isAlgebraic_padicComplexResidue p
  obtain ⟨U, hU, ha, -⟩ := exists_isAffineOpen_mem_and_subset
    (TopologicalSpace.Opens.mem_top a.support)
  let g := a.evalOs.comp (X.germOs U a.support ha)
  have he : a.eval ∘ X.rawOf U = g := by
    funext x
    simp only [Function.comp_apply, Scheme.pt.eval_def, X.rawOf_apply _ ha]
    rfl
  rw [Scheme.pt.evalField_eq_affine hU a ha, he]
  let e := Scheme.ΓSpecIso (.of (placeSubring p (algebraMap k ℂ_[p])))
  have hφ := f.finiteType_appLE (isAffineOpen_top _) hU le_top
  have he' : e.inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (CategoryTheory.ConcreteCategory.bijective_of_isIso e.inv).2
  exact finite_closure_range_of_finiteType (p := p) _ (hφ.comp he') g
    (finite_range_placeSubring p _)

/-- **The residue field of `placeSubring p σ` is perfect.** It embeds into the residue field of
`𝒪_{ℂ_p}`, which is algebraic over `𝔽_p` (`isAlgebraic_padicComplexResidue`), and an algebraic
extension of a perfect field is perfect (`Algebra.IsAlgebraic.perfectField`). -/
theorem perfectField_residueField_placeSubring {K : Type} [Field K] (p : ℕ) [Fact p.Prime]
    (σ : K →+* ℂ_[p]) : PerfectField (ResidueField (placeSubring p σ)) := by
  show PerfectField (ResidueField ((PadicComplexInt p).comap σ))
  have := Inertia.isLocalHom_restrict_comap (PadicComplexInt p) σ
  let g := ResidueField.map (σ.restrict ((PadicComplexInt p).comap σ) (PadicComplexInt p)
    fun _ ↦ id)
  have : CharP (ResidueField (PadicComplexInt p)) p := MetroLevels.charP_residueField
  have : CharP (ResidueField ((PadicComplexInt p).comap σ)) p := g.charP g.injective p
  let := (ZMod.castHom (dvd_refl p) (ResidueField (PadicComplexInt p))).toAlgebra
  let := (ZMod.castHom (dvd_refl p) (ResidueField ((PadicComplexInt p).comap σ))).toAlgebra
  have := isAlgebraic_padicComplexResidue p
  have : Algebra.IsAlgebraic (ZMod p) (ResidueField ((PadicComplexInt p).comap σ)) :=
    ⟨fun x ↦ (Algebra.IsAlgebraic.isAlgebraic (g x)).of_ringHom_of_comp_eq (RingHom.id _) g
      Function.surjective_id g.injective (Subsingleton.elim _ _)⟩
  exact Algebra.IsAlgebraic.perfectField (ZMod p)

end SectionConjecture.Standard
