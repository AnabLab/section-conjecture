import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.PartI.SpecialFibreStalk
import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.Standard.StrictHenselianUnramified
import TauCeti.FieldTheory.FunctionField.Place.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Residue function fields over a strictly henselian base

Let `T ⊆ ℂ_p` with `O_T = 𝒪_{ℂ_p} ∩ T`, and let `F_T → F` be fields over `T → ℂ_p`. If the
residue field of `O_T` is separably closed, it is the residue field `κ` of `ℂ_p`
(`bijective_residueField_map`). If a valuation subring `w` of `F` over `𝒪_{ℂ_p}` has a residue
field generated over `κ` by residues of elements of `F_T`, then `κ(w ∩ F_T) → κ(w)` is an
isomorphism too (`bijective_residueField_map_comap`). So `κ(w ∩ F_T)` is a function field over
`κ(O_T)` of the genus of `κ(w)` (`isFunctionField_and_genus_eq`). This is a step of
`SectionConjecture.Standard.valuations_functionField` (#2498).

The invariance of the genus under an isomorphism of pairs (constants, field) extends
`SectionConjecture.Curves.genus_eq_of_ringEquiv`, which treats an automorphism of one field of
constants, to an isomorphism between two of them.
-/

noncomputable section

open IsLocalRing SectionConjecture.CpExt

namespace SectionConjecture.Standard.ValuationsFunctionField

section Transport

variable {k k' K K' : Type} [Field k] [Field k'] [Field K] [Field K'] [Algebra k K]
  [Algebra k' K'] (σ : k ≃+* k') (e : K ≃+* K')
  (he : ∀ c : k, e (algebraMap k K c) = algebraMap k' K' (σ c))

/-- Transport of divisors along an isomorphism of pairs (constants, field). -/
def divisorEquiv : TauCeti.Divisor k K ≃+ TauCeti.Divisor k' K' :=
  Finsupp.domCongr (TauCeti.Place.equivOfRingEquiv σ e he)

/-- Transport keeps the coefficient at corresponding places. -/
theorem coeff_divisorEquiv (D : TauCeti.Divisor k K) (P : TauCeti.Place k K) :
    (divisorEquiv σ e he D).coeff (TauCeti.Place.equivOfRingEquiv σ e he P) = D.coeff P :=
  congrArg D.coeff (Equiv.symm_apply_apply _ P)

/-- Transport preserves degrees, because it preserves the degrees of places. -/
theorem degree_divisorEquiv (D : TauCeti.Divisor k K) :
    TauCeti.Divisor.degree (divisorEquiv σ e he D) = TauCeti.Divisor.degree D := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE =>
    rw [map_add, TauCeti.Divisor.degree_add, TauCeti.Divisor.degree_add, hD, hE]
  | single P n =>
    have : divisorEquiv σ e he (Finsupp.single P n) =
        Finsupp.single (TauCeti.Place.equivOfRingEquiv σ e he P) n :=
      Finsupp.equivMapDomain_single (TauCeti.Place.equivOfRingEquiv σ e he) P n
    rw [this, TauCeti.Divisor.degree_single, TauCeti.Divisor.degree_single,
      TauCeti.Place.degree_equivOfRingEquiv]

/-- `e` carries `L(D)` onto `L(e_* D)`. -/
theorem mem_riemannRochSpace_divisorEquiv_iff {D : TauCeti.Divisor k K} {f : K} :
    e f ∈ TauCeti.riemannRochSpace (divisorEquiv σ e he D) ↔
      f ∈ TauCeti.riemannRochSpace D := by
  simp only [TauCeti.mem_riemannRochSpace_iff]
  refine ((TauCeti.Place.equivOfRingEquiv σ e he).forall_congr fun P ↦ ?_).symm
  rw [TauCeti.Place.valuation_equivOfRingEquiv, e.symm_apply_apply, coeff_divisorEquiv]

/-- The restriction of `e` to `L(D) ≃+ L(e_* D)`. -/
def riemannRochSpaceEquiv (D : TauCeti.Divisor k K) :
    TauCeti.riemannRochSpace D ≃+ TauCeti.riemannRochSpace (divisorEquiv σ e he D) where
  toFun f := ⟨e f, (mem_riemannRochSpace_divisorEquiv_iff σ e he).mpr f.2⟩
  invFun g := ⟨e.symm g, (mem_riemannRochSpace_divisorEquiv_iff σ e he).mp (by
    rw [e.apply_symm_apply]
    exact g.2)⟩
  left_inv f := Subtype.ext (e.symm_apply_apply f)
  right_inv g := Subtype.ext (e.apply_symm_apply g)
  map_add' f g := Subtype.ext (map_add e (f : K) g)

/-- Transport preserves `ℓ(D)`. -/
theorem dim_divisorEquiv (D : TauCeti.Divisor k K) :
    TauCeti.Divisor.dim (divisorEquiv σ e he D) = TauCeti.Divisor.dim D := by
  rw [TauCeti.Divisor.dim_def, TauCeti.Divisor.dim_def]
  refine (congrArg Cardinal.toNat (rank_eq_of_equiv_equiv σ (riemannRochSpaceEquiv σ e he D)
    σ.bijective fun c f ↦ Subtype.ext ?_)).symm
  change e (c • (f : K)) = σ c • e f
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, he]

include he in
/-- **The genus is invariant under isomorphisms of pairs (constants, field).** -/
theorem genus_eq_of_ringEquiv : TauCeti.genus k K = TauCeti.genus k' K' := by
  rw [TauCeti.genus, TauCeti.genus]
  congr 1
  refine Set.ext fun n ↦ ⟨?_, ?_⟩
  · rintro ⟨D, rfl⟩
    exact ⟨divisorEquiv σ e he D, by simp only [degree_divisorEquiv, dim_divisorEquiv]⟩
  · rintro ⟨D, rfl⟩
    obtain ⟨D, rfl⟩ := (divisorEquiv σ e he).surjective D
    exact ⟨D, by simp only [degree_divisorEquiv, dim_divisorEquiv]⟩

include he in
/-- Being a function field in one variable is invariant under isomorphisms of pairs. -/
theorem isFunctionField_of_ringEquiv (h : TauCeti.IsFunctionField k' K') :
    TauCeti.IsFunctionField k K := by
  let _ : Algebra k k' := σ.toRingHom.toAlgebra
  let _ : Algebra k K' := ((algebraMap k' K').comp σ.toRingHom).toAlgebra
  have : IsScalarTower k k' K' := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite k k' := .of_surjective (Algebra.linearMap k k') σ.surjective
  have : Algebra.EssFiniteType k' K' := h.essFiniteType
  have : Algebra.EssFiniteType k K' := .comp k k' K'
  have h' : TauCeti.IsFunctionField k K' := by
    rw [TauCeti.isFunctionField_iff_trdeg_eq_one]
    exact TauCeti.trdeg_eq_one_iff_of_isAlgebraic_base.mp h.trdeg_eq_one
  exact SpecialFibreStalk.isFunctionField_of_algEquiv
    (AlgEquiv.ofRingEquiv (f := e.symm) fun c ↦ by
      rw [RingEquiv.symm_apply_eq, he]; rfl) h'

end Transport

section Residue

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  (T : IntermediateField k ℂ_[p])

/-- **The residue field of `O_T` is that of `ℂ_p`** if it is separably closed: the residue field
of `ℂ_p` is separable algebraic over it. -/
theorem bijective_residueField_map (hsc : IsSepClosed (ResidueField (intSubring p T))) :
    haveI := FundamentalInequality.isLocalHom_toMap (comap_padicComplexInt_intSubring T)
    Function.Bijective
      (ResidueField.map (FundamentalInequality.toMap (comap_padicComplexInt_intSubring T))) := by
  let _ := FundamentalInequality.residueAlgebra (comap_padicComplexInt_intSubring T)
  have := isSeparable_residueField_padicComplexInt p (κ := ResidueField (intSubring p T))
  exact IsSepClosed.algebraMap_bijective _ _

/-- If the residue field of `O_T` is separably closed, every integer of `ℂ_p` is congruent to an
integer of `T`. -/
theorem exists_residue_eq (hsc : IsSepClosed (ResidueField (intSubring p T)))
    (c : ResidueField (PadicComplexInt p)) :
    ∃ t : intSubring p T, residue _
      (FundamentalInequality.toMap (comap_padicComplexInt_intSubring T) t) = c := by
  obtain ⟨x, hx⟩ := (bijective_residueField_map T hsc).2 c
  obtain ⟨t, rfl⟩ := residue_surjective x
  exact ⟨t, hx⟩

variable {F : Type} [Field F] [Algebra ℂ_[p] F] {FT : Type} [Field FT] [Algebra T FT]
  [Algebra FT F] [IsScalarTower T FT F] {w : ValuationSubring F}
  (hw : w.comap (algebraMap ℂ_[p] F) = PadicComplexInt p)

include hw in
/-- `w ∩ F_T` lies over `O_T`. -/
theorem comap_comap_eq :
    (w.comap (algebraMap FT F)).comap (algebraMap T FT) = intSubring p T := by
  ext t
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
    ← IsScalarTower.algebraMap_apply T FT F, IsScalarTower.algebraMap_apply T ℂ_[p] F,
    ← ValuationSubring.mem_comap, hw]
  rfl

/-- **The residue field of `w ∩ F_T` is that of `w`**, if `κ(w)` is generated over the residue
field of `ℂ_p` by residues of elements of `F_T`. -/
theorem bijective_residueField_map_comap
    (hsc : IsSepClosed (ResidueField (intSubring p T))) {S : Set (ResidueField w)}
    (hS : ∀ y ∈ S, ∃ x : FT, ∃ hx : algebraMap FT F x ∈ w, residue w ⟨_, hx⟩ = y)
    (hgen : letI := residueAlgebra hw
      IntermediateField.adjoin (ResidueField (PadicComplexInt p)) S = ⊤) :
    haveI := FundamentalInequality.isLocalHom_toMap (rfl :
      w.comap (algebraMap FT F) = w.comap (algebraMap FT F))
    Function.Bijective (ResidueField.map (FundamentalInequality.toMap (rfl :
      w.comap (algebraMap FT F) = w.comap (algebraMap FT F)))) := by
  have := FundamentalInequality.isLocalHom_toMap (rfl :
    w.comap (algebraMap FT F) = w.comap (algebraMap FT F))
  let _ := residueAlgebra hw
  set e := ResidueField.map (FundamentalInequality.toMap (rfl :
    w.comap (algebraMap FT F) = w.comap (algebraMap FT F)))
  have he (x : FT) (hx : algebraMap FT F x ∈ w) : e (residue _ ⟨x, hx⟩) = residue w ⟨_, hx⟩ :=
    rfl
  refine ⟨e.injective, fun y ↦ ?_⟩
  let R : IntermediateField (ResidueField (PadicComplexInt p)) (ResidueField w) :=
    { e.fieldRange with
      algebraMap_mem' := fun c ↦ by
        obtain ⟨t, rfl⟩ := exists_residue_eq T hsc c
        have ht : (t : T) ∈ (w.comap (algebraMap FT F)).comap (algebraMap T FT) := by
          rw [comap_comap_eq T hw]
          exact t.2
        refine ⟨residue _ ⟨algebraMap T FT t, ht⟩, ?_⟩
        refine (he _ ht).trans (congrArg (residue w) (Subtype.ext ?_))
        change algebraMap FT F (algebraMap T FT t) = algebraMap ℂ_[p] F ((t : T) : ℂ_[p])
        rw [← IsScalarTower.algebraMap_apply T FT F, IsScalarTower.algebraMap_apply T ℂ_[p] F]
        rfl }
  have hR : IntermediateField.adjoin (ResidueField (PadicComplexInt p)) S ≤ R := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hS y hy
    exact ⟨residue _ ⟨x, hx⟩, he x hx⟩
  rw [hgen] at hR
  exact hR (show y ∈ (⊤ : IntermediateField _ _) from trivial)

/-- **The residue field of `w ∩ F_T` is a function field over that of `O_T`, of the genus of
`κ(w)`.** -/
theorem isFunctionField_and_genus_eq
    (hsc : IsSepClosed (ResidueField (intSubring p T))) {S : Set (ResidueField w)}
    (hS : ∀ y ∈ S, ∃ x : FT, ∃ hx : algebraMap FT F x ∈ w, residue w ⟨_, hx⟩ = y)
    (hgen : letI := residueAlgebra hw
      IntermediateField.adjoin (ResidueField (PadicComplexInt p)) S = ⊤)
    (hκ : letI := residueAlgebra hw
      TauCeti.IsFunctionField (ResidueField (PadicComplexInt p)) (ResidueField w))
    (hv : (w.comap (algebraMap FT F)).comap (algebraMap T FT) = intSubring p T) :
    (letI := FundamentalInequality.residueAlgebra hv;
      TauCeti.IsFunctionField (ResidueField (intSubring p T))
        (ResidueField (w.comap (algebraMap FT F)))) ∧
    (letI := FundamentalInequality.residueAlgebra hv;
      TauCeti.genus (ResidueField (intSubring p T))
        (ResidueField (w.comap (algebraMap FT F)))) =
      (letI := residueAlgebra hw;
      TauCeti.genus (ResidueField (PadicComplexInt p)) (ResidueField w)) := by
  have := FundamentalInequality.isLocalHom_toMap (comap_padicComplexInt_intSubring T)
  have := FundamentalInequality.isLocalHom_toMap (rfl :
    w.comap (algebraMap FT F) = w.comap (algebraMap FT F))
  let _ := residueAlgebra hw
  let _ := FundamentalInequality.residueAlgebra hv
  let σ := RingEquiv.ofBijective _ (bijective_residueField_map T hsc)
  let e := RingEquiv.ofBijective _ (bijective_residueField_map_comap T hw hsc hS hgen)
  have he (c : ResidueField (intSubring p T)) :
      e (algebraMap _ (ResidueField (w.comap (algebraMap FT F))) c) =
        algebraMap (ResidueField (PadicComplexInt p)) (ResidueField w) (σ c) := by
    obtain ⟨t, rfl⟩ := residue_surjective c
    refine congrArg (residue w) (Subtype.ext ?_)
    change algebraMap FT F (algebraMap T FT t) = algebraMap ℂ_[p] F ((t : T) : ℂ_[p])
    rw [← IsScalarTower.algebraMap_apply T FT F, IsScalarTower.algebraMap_apply T ℂ_[p] F]
    rfl
  exact ⟨isFunctionField_of_ringEquiv σ e he hκ, genus_eq_of_ringEquiv σ e he⟩

end Residue

end SectionConjecture.Standard.ValuationsFunctionField
