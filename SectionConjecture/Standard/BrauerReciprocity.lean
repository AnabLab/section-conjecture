import SectionConjecture.Standard.TateDuality
import SectionConjecture.Standard.GlobalEulerProduct
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Real
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.InvariantMap
import SectionConjecture.Standard.BrauerReciprocity.Corestriction
import SectionConjecture.Standard.BrauerReciprocity.Factors
import SectionConjecture.Standard.BrauerReciprocity.Padic
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Brauer.BrBaseChange
import SectionConjecture.Standard.PadicSylow
import SectionConjecture.Standard.BrauerReciprocity.Cyclic
import SectionConjecture.Standard.BrauerReciprocity.Inertia
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
import SectionConjecture.Standard.BrauerReciprocity.Rational

/-!
# The sum of the local invariants of a global Brauer class

We use continuous cohomology with discrete units of a chosen algebraic closure, so the
localization maps use the same decomposition homomorphisms as in `TateDuality`.
For the application in `PoitouTate`, it suffices to know that the finite part of the sum
is killed by two.
-/

noncomputable section

open TauCeti TauCeti.ClassFieldTheory CategoryTheory TensorProduct ContCohomology

namespace SectionConjecture.Standard

section Units

variable (L Lb : Type) [Field L] [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]

/-- The discrete units of an algebraic closure, written additively, with their
Krull-continuous Galois action. -/
def globalUnitsRep : TopRep ℤ Gal(Lb/L) :=
  let : TopologicalSpace (Additive Lbˣ) := ⊥
  let : DiscreteTopology (Additive Lbˣ) := ⟨rfl⟩
  let : ContinuousSMul Gal(Lb/L) (Additive Lbˣ) :=
    continuousSMul_iff_stabilizer_isOpen.mpr fun u => stabilizer_isOpen_units (K := L) u.toMul
  ofDiscreteModule ℤ Gal(Lb/L) (Additive Lbˣ)

instance : DiscreteTopology (globalUnitsRep L Lb).V := ⟨rfl⟩

attribute [local instance] TopRep.distribMulAction in
/-- Each unit has open stabilizer in the Krull topology. -/
theorem continuousSMul_globalUnitsRep : ContinuousSMul Gal(Lb/L) (globalUnitsRep L Lb).V :=
  continuousSMul_iff_stabilizer_isOpen.mpr fun u =>
    stabilizer_isOpen_units (K := L) (Additive.toMul (α := Lbˣ) u)

variable {L Lb} {F : Type} [Field F] [CharZero F] [Algebra L F]

private def toSeparableClosure (ι : Lb →ₐ[L] AlgebraicClosure F) :
    Lb →+* SeparableClosure F :=
  ι.toRingHom.codRestrict (separableClosure F (AlgebraicClosure F)).toSubring
    (fun x => mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable F (ι x)))

/-- The embedding of algebraic closures induces a map on their unit coefficients,
equivariant for the decomposition map. -/
def unitsComparison (ι : Lb →ₐ[L] AlgebraicClosure F) :
    TopRep.res (decompHom ι : Field.absoluteGaloisGroup F →* Gal(Lb/L))
      (globalUnitsRep L Lb) ⟶ unitsRep F :=
  TopRep.ofHom
    { toLinearMap := (Units.map (toSeparableClosure ι).toMonoidHom).toAdditive.toIntLinearMap
      cont := by
        let : DiscreteTopology (TopRep.res
            (decompHom ι : Field.absoluteGaloisGroup F →* Gal(Lb/L)) (globalUnitsRep L Lb)).V :=
          inferInstanceAs (DiscreteTopology (globalUnitsRep L Lb).V)
        exact continuous_of_discreteTopology
      isIntertwining' σ := ContinuousLinearMap.ext fun x => by
        apply (Additive.toMul (α := (SeparableClosure F)ˣ)).injective
        refine Units.ext (Subtype.ext ?_)
        let u : Lbˣ := Additive.toMul (α := Lbˣ) x
        change ι (decompHom ι σ (u : Lb)) =
          (absoluteGaloisGroupRestrictEquiv F σ (toSeparableClosure ι u) : AlgebraicClosure F)
        exact (decompHom_spec ι σ _).trans
          (coe_absoluteGaloisGroupRestrictEquiv_apply (K := F) σ (toSeparableClosure ι u)).symm }

/-- Brauer localization along an embedding of algebraic closures. -/
abbrev locBr (ι : Lb →ₐ[L] AlgebraicClosure F) :
    continuousCohomology 2 (globalUnitsRep L Lb) ⟶ continuousCohomology 2 (unitsRep F) :=
  ContinuousCohomology.map (decompHom ι) (unitsComparison ι) 2

end Units

/-- Twice a real invariant vanishes. -/
theorem two_nsmul_realInv (x : Br ℝ) : 2 • realInv x = 0 := by
  rw [realInv_apply]
  split
  · exact smul_zero _
  · rw [← AddCircle.coe_nsmul, show (2 : ℕ) • (1 / 2 : ℚ) = 1 by norm_num,
      AddCircle.coe_period]

/-- A full set of completions above the rational prime `ℓ`, with embeddings of the chosen
algebraic closure. The tensor product decomposition counts each place exactly once. -/
structure BrauerFactors (L Lb : Type) [Field L] [NumberField L] [Field Lb] [Algebra L Lb]
    (ℓ : Nat.Primes) where
  I : Type
  [finite : Finite I]
  F : I → Type
  [field : ∀ i, Field (F i)]
  [charZero : ∀ i, CharZero (F i)]
  [overL : ∀ i, Algebra L (F i)]
  [overPadic : ∀ i, Algebra ℚ_[ℓ.val] (F i)]
  [valuation : ∀ i, ValuativeRel (F i)]
  [topology : ∀ i, TopologicalSpace (F i)]
  [localField : ∀ i, IsNonarchimedeanLocalField (F i)]
  ι : ∀ i, Lb →ₐ[L] AlgebraicClosure (F i)
  complete : Function.Bijective (padicCompletionsMap ℓ.val L F)

attribute [instance] BrauerFactors.finite BrauerFactors.field BrauerFactors.charZero
  BrauerFactors.overL BrauerFactors.overPadic BrauerFactors.valuation BrauerFactors.topology
  BrauerFactors.localField

variable {L Lb : Type} [Field L] [NumberField L] [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]

/-- Localization at a real place, using the given embedding of `L` into `ℝ`. -/
def realLocBr (σ : L →ₐ[ℚ] ℝ) (x : continuousCohomology 2 (globalUnitsRep L Lb)) : Br ℝ :=
  letI : Algebra L ℝ := σ.toRingHom.toAlgebra
  locBr (IsAlgClosed.lift : Lb →ₐ[L] AlgebraicClosure ℝ) x

/-- The sum of the invariants above a rational prime. -/
def BrauerFactors.invSum {ℓ : Nat.Primes} (v : BrauerFactors L Lb ℓ)
    (x : continuousCohomology 2 (globalUnitsRep L Lb)) : AddCircle (1 : ℚ) :=
  ∑ᶠ i, brInv (v.F i) (locBr (v.ι i) x)

end SectionConjecture.Standard

end

section

/-! # Vanishing of the localizations outside a finite set -/

open TauCeti ContCohomology

namespace SectionConjecture.Standard.BrauerSupport

attribute [local instance] TopRep.distribMulAction

attribute [local instance] krullTopology_t2 continuousSMul_globalUnitsRep

/-- A global Brauer class has a continuous cocycle of bounded torsion values. This provides
the finite-support step in the reciprocity formula used in draft §5, `splitglobal.tex`
l.357–371. -/
theorem exists_torsion_cocycle {L Lb : Type} [Field L] [NumberField L] [Field Lb]
    [Algebra L Lb] [IsAlgClosure L Lb] [CharZero Lb]
    (x : continuousCohomology 2 (globalUnitsRep L Lb)) :
    ∃ c : Z2 Gal(Lb/L) (globalUnitsRep L Lb).V,
      (globalUnitsRep L Lb).explicitH2AddEquivContinuousCohomologyOfDiscrete
        (H2pi _ _ c) = x ∧
        ∃ n : ℕ, 0 < n ∧ ∀ g h : Gal(Lb/L), n • c.val (g, h) = 0 := by
  let G := Gal(Lb/L)
  let M := (globalUnitsRep L Lb).V
  let e : H2 G M ≃+ continuousCohomology 2 (globalUnitsRep L Lb) :=
    (globalUnitsRep L Lb).explicitH2AddEquivContinuousCohomologyOfDiscrete
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (TauCeti.ContinuousCohomology.isAddTorsion_continuousCohomology 1 x)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (e.symm x)
  have hclass : e (H2pi G M a) = x :=
    (congrArg e ha).trans (e.apply_symm_apply x)
  have hna : H2pi G M (n • a) = 0 := e.injective (by
    rw [map_nsmul, map_nsmul, hclass, hnx, map_zero])
  obtain ⟨b, hb, hba⟩ := mem_B2_iff.mp (H2pi_eq_zero_iff.mp hna)
  have hsurj : Function.Surjective (fun m : M => n • m) := by
    have : IsAlgClosed Lb := IsAlgClosure.isAlgClosed L
    intro m
    let u : Lbˣ := Additive.toMul (α := Lbˣ) m
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : Lb) hn
    have hz0 : z ≠ 0 := by
      intro h
      exact Units.ne_zero u (by simpa [h, zero_pow hn.ne'] using hz.symm)
    let w : Lbˣ := Units.mk0 z hz0
    refine ⟨(Additive.ofMul w : M), ?_⟩
    change n • Additive.ofMul w = Additive.ofMul u
    rw [← ofMul_pow]
    exact congrArg Additive.ofMul (Units.ext hz)
  obtain ⟨v, hv, hvb⟩ := exists_continuous_lift hsurj hb
  have hvB : d1 G M v ∈ B2 G M := mem_B2_iff.mpr ⟨v, hv, rfl⟩
  let w : Z2 G M := ⟨d1 G M v, B2_le_Z2 G M hvB⟩
  have hw0 : H2pi G M w = 0 := H2pi_eq_zero_iff.mpr hvB
  have hmul : n • w = n • a := by
    apply Subtype.ext
    change n • d1 G M v = (n • a).val
    rw [← map_nsmul, show n • v = b from funext hvb]
    exact hba
  refine ⟨a - w, ?_, n, hn, fun g h => ?_⟩
  · change e (H2pi G M (a - w)) = x
    rw [map_sub, hw0, sub_zero, hclass]
  · have hzero : n • (a - w) = 0 := by rw [nsmul_sub, hmul, sub_self]
    exact congrArg (fun c : Z2 G M => c.val (g, h)) hzero

open TauCeti.ClassFieldTheory ValuativeRel CategoryTheory

variable {L Lb : Type} [Field L] [NumberField L] [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]
  [CharZero Lb]

private theorem exists_ramification_set (U : OpenNormalSubgroup Gal(Lb/L)) :
    ∃ S : Finset ℕ, PartI.ramKernel L Lb S ≤ U.toSubgroup := by
  have hU : PartI.ramKernel L Lb Set.univ ≤ U.toSubgroup := by
    apply Subgroup.topologicalClosure_minimal _ _ U.toOpenSubgroup.isClosed
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨W, hW, -⟩
    exact (hW (Set.mem_univ _)).elim
  obtain ⟨S, -, -, hS⟩ := exists_finset_ramKernel_le U hU ∅ (Set.subset_univ _)
  exact ⟨S, hS⟩

private theorem eq_zero_of_unramified_cocycle
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (c : Z2 (Field.absoluteGaloisGroup F) (unitsRep F).V)
    (n : ℕ) [NeZero n] (hn : ∀ g h, n • c.val (g, h) = 0)
    (U : OpenNormalSubgroup (Field.absoluteGaloisGroup F))
    (hU : TauCeti.inertiaSubgroup F ≤ U.toSubgroup)
    (hc : ∀ g g' h h' : Field.absoluteGaloisGroup F,
      (g : Field.absoluteGaloisGroup F ⧸ U.toSubgroup) = g' →
      (h : Field.absoluteGaloisGroup F ⧸ U.toSubgroup) = h' → c.val (g, h) = c.val (g', h')) :
    H2pi _ _ c = 0 := by
  obtain ⟨d, hd, χ, hχ, hcomp⟩ := exists_unramified_cyclic U hU n
  have : NeZero (d * n) := ⟨Nat.mul_ne_zero (NeZero.ne d) (NeZero.ne n)⟩
  have hc' (x y z : Field.absoluteGaloisGroup F) :
      x • c.val (y, z) - c.val (x * y, z) + c.val (x, y * z) - c.val (x, y) = 0 := by
    have e := (mem_Z2_iff.mp c.2).2 x y z
    calc
      _ = x • c.val (y, z) + c.val (x, y * z) - (c.val (x * y, z) + c.val (x, y)) := by abel
      _ = 0 := sub_eq_zero.mpr e.symm
  obtain ⟨b, hb⟩ := exists_cyclic_coboundary n d χ.toMonoidHom hχ
    (fun g h ↦ c.val (g, h)) hc' hn
    (fun x x' y y' h₁ h₂ ↦ hc x x' y y' (hcomp _ _ h₁) (hcomp _ _ h₂))
  apply H2pi_eq_zero_iff.mpr
  refine mem_B2_iff'.mpr ⟨fun g ↦ b (χ g).toAdd, ?_, hb⟩
  exact (continuous_of_discreteTopology (f := fun z : Multiplicative (ZMod (d * n)) ↦
    b z.toAdd)).comp χ.continuous

/-- Each global class is zero locally outside the places over finitely many rational
primes, independently of the choice of local embeddings (Milne, CFT VIII, §4). -/
theorem exists_finset_locBr_eq_zero (x : continuousCohomology 2 (globalUnitsRep L Lb)) :
    ∃ S : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ S →
      ∀ (F : Type) [Field F] [CharZero F] [Algebra L F] [Algebra ℚ_[p] F]
        [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
        (ι : Lb →ₐ[L] AlgebraicClosure F), locBr ι x = 0 := by
  obtain ⟨z, rfl, n, hn, hz⟩ := exists_torsion_cocycle x
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨U, c, hc⟩ := exists_openNormalSubgroup_descendZ2 z
  obtain ⟨S, hS⟩ := exists_ramification_set U
  refine ⟨S, ?_⟩
  intro p hp hpS F _ _ _ _ _ _ _ ι
  have := residueChar p F
  let φ := decompHom ι
  let V : OpenNormalSubgroup (Field.absoluteGaloisGroup F) :=
    { toOpenSubgroup := U.toOpenSubgroup.comap φ.toMonoidHom φ.continuous
      isNormal' := U.isNormal'.comap φ.toMonoidHom }
  have hV : TauCeti.inertiaSubgroup F ≤ V.toSubgroup :=
    fun _ h ↦ hS (decomp_inertia_le_ramKernel ι hpS h)
  let f : (globalUnitsRep L Lb).V →+ (unitsRep F).V :=
    (unitsComparison ι).hom.toContinuousLinearMap.toLinearMap.toAddMonoidHom
  have he (σ : Field.absoluteGaloisGroup F) (u : (globalUnitsRep L Lb).V) :
      f (φ σ • u) = σ • f u :=
    DFunLike.congr_fun ((unitsComparison ι).hom.isIntertwining' σ) u
  rw [locBr, TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete_map
    (globalUnitsRep L Lb) (unitsRep F) φ (unitsComparison ι) f (fun _ ↦ rfl) he,
    map_eq_zero_iff _ (unitsRep F).explicitH2AddEquivContinuousCohomologyOfDiscrete.injective]
  let w := cocyclesMap2 _ _ _ _ φ f continuous_of_discreteTopology he z
  refine eq_zero_of_unramified_cocycle w n ?_ V hV ?_
  · intro g h
    change n • f (z.val (φ g, φ h)) = 0
    rw [← map_nsmul, hz, map_zero]
  · have eq (g h : Field.absoluteGaloisGroup F)
        (e : (g : Field.absoluteGaloisGroup F ⧸ V.toSubgroup) = h) :
        (φ g : Gal(Lb/L) ⧸ U.toSubgroup) = φ h := by
      rw [QuotientGroup.eq] at e ⊢
      rw [← map_inv, ← map_mul]
      exact e
    intro g g' h h' eg eh
    change f (z.val (φ g, φ h)) = f (z.val (φ g', φ h'))
    rw [← hc, ← hc, eq g g' eg, eq h h' eh]

/-- The sums over the places above individual rational primes have finite support. -/
theorem finite_support_invSum (v : ∀ ℓ : Nat.Primes, BrauerFactors L Lb ℓ)
    (x : continuousCohomology 2 (globalUnitsRep L Lb)) :
    (Function.support fun ℓ ↦ (v ℓ).invSum x).Finite := by
  obtain ⟨S, hS⟩ := exists_finset_locBr_eq_zero x
  refine (S.finite_toSet.preimage (f := fun ℓ : Nat.Primes ↦ ℓ.val)
    Subtype.val_injective.injOn).subset ?_
  intro ℓ hℓ
  by_contra hp
  apply hℓ
  have : Fact ℓ.val.Prime := ⟨ℓ.property⟩
  exact finsum_eq_zero_of_forall_eq_zero fun i ↦ by
    rw [hS ℓ.val hp ((v ℓ).F i) ((v ℓ).ι i), brInv_eq_comp, Function.comp_apply]
    exact map_zero (unramifiedBrInv _)

end SectionConjecture.Standard.BrauerSupport

end

/-! # Comparison of localization with scalar extension on the Brauer group -/

noncomputable section

open TauCeti TauCeti.ContCohomology TauCeti.ClassFieldTheory
open CategoryTheory

namespace SectionConjecture.Standard.BrauerSupport

attribute [local instance] TopRep.distribMulAction

variable {L Lb : Type} [Field L] [NumberField L] [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]

attribute [local instance] krullTopology_t2 continuousSMul_globalUnitsRep

/-- One class over the canonical separable closure computes all localizations, including
the real ones. The comparison works for any choice of embeddings at the places. -/
theorem exists_brBaseChange_eq_locBr (x : continuousCohomology 2 (globalUnitsRep L Lb)) :
    ∃ y : Br L, ∀ (F : Type) [Field F] [CharZero F] [Algebra L F]
      (ι : Lb →ₐ[L] AlgebraicClosure F), brBaseChange L F y = locBr ι x := by
  let e := IsAlgClosure.equiv L Lb (SeparableClosure L)
  let φ : AbsoluteGaloisGroup L →ₜ* Gal(Lb/L) :=
    ⟨(AlgEquiv.autCongr e.symm).toMonoidHom, continuous_algEquiv_autCongr e.symm⟩
  let f : (globalUnitsRep L Lb).V →+ UnitsCoeff L :=
    (Units.map e.toAlgHom.toMonoidHom).toAdditive
  have he (σ : AbsoluteGaloisGroup L) (u : (globalUnitsRep L Lb).V) : f (φ σ • u) = σ • f u := by
    refine Additive.toMul.injective (Units.ext ?_)
    let a : Lbˣ := Additive.toMul (α := Lbˣ) u
    change e (e.symm (σ (e a))) = σ (e a)
    rw [e.apply_symm_apply]
  obtain ⟨z, rfl⟩ :=
    (globalUnitsRep L Lb).explicitH2AddEquivContinuousCohomologyOfDiscrete.surjective x
  refine ⟨unitsRepH2Equiv L (explicitMap2 _ _ _ _ φ f continuous_of_discreteTopology he z), ?_⟩
  intro F _ _ _ ι
  let τ : SeparableClosure L →ₐ[L] SeparableClosure F :=
    (ι.comp e.symm.toAlgHom).codRestrict
      ((separableClosure F (AlgebraicClosure F)).toSubalgebra.restrictScalars L)
      (fun a ↦ mem_separableClosure_iff.mpr (Algebra.IsSeparable.isSeparable F _))
  have hφ (σ : Field.absoluteGaloisGroup F) :
      φ (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv F σ)) = decompHom ι σ := by
    symm
    rw [decompHom_eq_iff]
    intro a
    have hg := congrArg Subtype.val
      (absoluteGaloisGroupMap_commutes τ (absoluteGaloisGroupRestrictEquiv F σ) (e a))
    refine hg.trans ((coe_absoluteGaloisGroupRestrictEquiv_apply (K := F) σ (τ (e a))).trans ?_)
    change DFunLike.coe (F := Gal(AlgebraicClosure F/F)) σ (ι (e.symm (e a))) = _
    rw [e.symm_apply_apply]
  let g : (globalUnitsRep L Lb).V →+ (unitsRep F).V :=
    (unitsComparison ι).hom.toContinuousLinearMap.toLinearMap.toAddMonoidHom
  have hg (σ : Field.absoluteGaloisGroup F) (u : (globalUnitsRep L Lb).V) :
      g (decompHom ι σ • u) = σ • g u :=
    DFunLike.congr_fun ((unitsComparison ι).hom.isIntertwining' σ) u
  rw [brBaseChange_apply L F τ, AddEquiv.symm_apply_apply, unitsRepH2Equiv_apply,
    locBr, TopRep.explicitH2AddEquivContinuousCohomologyOfDiscrete_map
      (globalUnitsRep L Lb) (unitsRep F) (decompHom ι) (unitsComparison ι) g (fun _ ↦ rfl) hg]
  congr 1
  induction z using QuotientAddGroup.induction_on with
  | _ c =>
    apply congrArg (fun w : Z2 (Field.absoluteGaloisGroup F) (unitsRep F).V ↦
      (w : H2 (Field.absoluteGaloisGroup F) (unitsRep F).V))
    apply Subtype.ext
    funext p
    change unitsCoeffEquivUnitsRep F (unitsCoeffBaseChange τ (f (c.val
      (φ (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv F p.1)),
       φ (absoluteGaloisGroupMap τ (absoluteGaloisGroupRestrictEquiv F p.2)))))) =
      g (c.val (decompHom ι p.1, decompHom ι p.2))
    rw [hφ, hφ]
    refine Additive.toMul.injective (Units.ext (Subtype.ext ?_))
    let a : Lbˣ := Additive.toMul (α := Lbˣ) (c.val (decompHom ι p.1, decompHom ι p.2))
    change ι (e.symm (e a)) = ι a
    rw [e.symm_apply_apply]

end SectionConjecture.Standard.BrauerSupport

end

/-! # Invariants of corestrictions at the places of the rational field -/

noncomputable section

open TauCeti.ClassFieldTheory TauCeti.ContCohomology
open scoped BigOperators

namespace SectionConjecture.Standard.BrauerSupport

/-- The invariant of the sum of local corestrictions is the sum of the invariants over `ℓ`. -/
theorem invMap_cor_sum {L Lb : Type} [Field L] [NumberField L] [Field Lb] [Algebra L Lb]
    [IsAlgClosure L Lb] {ℓ : Nat.Primes} (v : BrauerFactors L Lb ℓ) [Fintype v.I]
    [∀ i, FiniteDimensional ℚ_[ℓ.val] (v.F i)]
    (ρ : ∀ i, v.F i →ₐ[ℚ_[ℓ.val]] SeparableClosure ℚ_[ℓ.val])
    (x : continuousCohomology 2 (globalUnitsRep L Lb)) (y : Br L)
    (hy : ∀ (F : Type) [Field F] [CharZero F] [Algebra L F]
      (ι : Lb →ₐ[L] AlgebraicClosure F), brBaseChange L F y = locBr ι x) :
    invMap ℚ_[ℓ.val] (∑ i, brCor ℚ_[ℓ.val] (v.F i) (ρ i) (brBaseChange L (v.F i) y)) =
      v.invSum x := by
  rw [map_sum, BrauerFactors.invSum, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let : ValuativeExtension ℚ_[ℓ.val] (v.F i) := padicExtension ℓ.val (v.F i)
  rw [invMap_brCor, hy (v.F i) (v.ι i)]
  have h := mem_unramifiedBr (v.F i) (locBr (v.ι i) x)
  exact (invMap_eq_unramifiedBrInv _ _ h).trans (brInv_of_mem h).symm

end SectionConjecture.Standard.BrauerSupport

open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open CategoryTheory

namespace SectionConjecture.Standard.BrauerSupport

private def intoSep (K M : Type) [Field K] [CharZero K] [Field M]
    [Algebra K M] [FiniteDimensional K M] : M →ₐ[K] SeparableClosure K := IsSepClosed.lift

variable {L Lb : Type} [Field L] [NumberField L] [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]
  (σ : L →ₐ[ℚ] SeparableClosure ℚ)
  (x : continuousCohomology 2 (globalUnitsRep L Lb)) (y : Br L)
  (hy : ∀ (F : Type) [Field F] [CharZero F] [Algebra L F]
    (ι : Lb →ₐ[L] AlgebraicClosure F), brBaseChange L F y = locBr ι x)

include hy in
/-- The nonarchimedean invariant after corestriction is the sum over all factors. -/
theorem finite_sum_cor {ℓ : Nat.Primes} (v : BrauerFactors L Lb ℓ) :
    invMap ℚ_[ℓ.val] (brBaseChange ℚ ℚ_[ℓ.val] (brCor ℚ L σ y)) = v.invSum x := by
  let _ := Fintype.ofFinite v.I
  let _ : ∀ i, FiniteDimensional ℚ_[ℓ.val] (v.F i) :=
    fun i ↦ finiteDimensional_padic ℓ.val (v.F i)
  let ρ (i : v.I) : v.F i →ₐ[ℚ_[ℓ.val]] SeparableClosure ℚ_[ℓ.val] := intoSep _ _
  rw [brBaseChange_brCor v.F (bijective_padic_embeddings L ℓ v.F v.complete) σ ρ]
  exact invMap_cor_sum v ρ x y hy

set_option maxRecDepth 2500 in
include hy in
/-- The archimedean invariant after corestriction is the sum over the real embeddings.
The complex factors have trivial Brauer group. -/
theorem real_sum_cor :
    realInv (brBaseChange ℚ ℝ (brCor ℚ L σ y)) =
      ∑ᶠ ψ : L →ₐ[ℚ] ℝ, realInv (realLocBr ψ x) := by
  let ρ (i : ArchIndex L) : ArchField L i →ₐ[ℝ] SeparableClosure ℝ := intoSep _ _
  rw [brBaseChange_brCor (ArchField L) (archComposition_bijective L) σ ρ, map_sum,
    Fintype.sum_sum_type, finsum_eq_sum_of_fintype]
  have hz (w : ArchComplexPlaces L) :
      realInv (brCor ℝ (ArchField L (.inr w)) (ρ (.inr w))
        (brBaseChange L (ArchField L (.inr w)) y)) = 0 := by
    have : Subsingleton (Br (ArchField L (.inr w))) := inferInstanceAs (Subsingleton (Br ℂ))
    rw [Subsingleton.elim (brBaseChange _ _ y) 0, map_zero, map_zero]
  rw [Finset.sum_eq_zero (fun w _ ↦ hz w), add_zero]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  let σ' : ℝ →ₐ[ℝ] SeparableClosure ℝ := ρ (.inl ψ)
  let : Algebra L ℝ := ψ.toRingHom.toAlgebra
  have hi := brCor_self (F := ℝ) σ' (brBaseChange L ℝ y)
  have hc := hy ℝ (IsAlgClosed.lift : Lb →ₐ[L] AlgebraicClosure ℝ)
  have hi' := congrArg realInv (hi.trans hc)
  unfold realLocBr
  exact hi'

end SectionConjecture.Standard.BrauerSupport

end

noncomputable section

open TauCeti TauCeti.ClassFieldTheory CategoryTheory ContCohomology

namespace SectionConjecture.Standard

variable {L Lb : Type} [Field L] [NumberField L] [Field Lb] [Algebra L Lb] [IsAlgClosure L Lb]

/-- The sum formula of Albert–Brauer–Hasse–Noether.
For a Brauer class of a number field, the local invariants have finite support and sum
to zero. The finite places are grouped by rational prime, using the decomposition of
`ℚ_ℓ ⊗_ℚ L` into completions. A real place contributes `0` or `1/2` and complex places
contribute zero.

J. S. Milne, *Class Field Theory*, Chapter VIII, Theorem 4.2 and Example 4.4(b)
(the fundamental exact sequence). Also Neukirch–Schmidt–Wingberg, *Cohomology of
Number Fields*, 2nd ed., (8.1.17). The finite-support assertion follows from
the torsion cocycle calculation. For the sum, corestrict to the rational field and
use the Mackey formula separately at each rational place. -/
theorem finsum_brInv_add_finsum_realInv_eq_zero
    (v : ∀ ℓ : Nat.Primes, BrauerFactors L Lb ℓ)
    (x : continuousCohomology 2 (globalUnitsRep L Lb)) :
    (Function.support fun ℓ ↦ (v ℓ).invSum x).Finite ∧
      (∑ᶠ ℓ, (v ℓ).invSum x) + (∑ᶠ σ : L →ₐ[ℚ] ℝ, realInv (realLocBr σ x)) = 0 := by
  have : CharZero Lb := charZero_of_injective_algebraMap (algebraMap L Lb).injective
  refine ⟨BrauerSupport.finite_support_invSum v x, ?_⟩
  obtain ⟨y, hy⟩ := BrauerSupport.exists_brBaseChange_eq_locBr x
  let σ : L →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
  have h := finsum_invMap_rat_add_realInv_eq_zero (brCor ℚ L σ y)
  rw [BrauerSupport.real_sum_cor σ x y hy] at h
  refine Eq.trans (congrArg (· + _) (finsum_congr ?_)) h
  exact fun ℓ ↦ (BrauerSupport.finite_sum_cor σ x y hy (v ℓ)).symm

/-- The sum over just the finite places is killed by two, since each real invariant is. -/
theorem two_nsmul_finsum_brInv_eq_zero (v : ∀ ℓ : Nat.Primes, BrauerFactors L Lb ℓ)
    (x : continuousCohomology 2 (globalUnitsRep L Lb)) :
    2 • ∑ᶠ ℓ, (v ℓ).invSum x = 0 := by
  let _ := Fintype.ofFinite (L →ₐ[ℚ] ℝ)
  rw [eq_neg_of_add_eq_zero_left (finsum_brInv_add_finsum_realInv_eq_zero v x).2,
    smul_neg, finsum_eq_sum_of_fintype, Finset.smul_sum]
  simp only [two_nsmul_realInv, Finset.sum_const_zero, neg_zero]

end SectionConjecture.Standard
