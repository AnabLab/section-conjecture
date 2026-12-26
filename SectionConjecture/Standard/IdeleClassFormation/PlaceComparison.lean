import SectionConjecture.Standard.IdeleClassFormation.InvariantComparison
import SectionConjecture.Standard.IdeleClassFormation.ExplicitPlace

/-!
# Changing the global closure in a local restriction

Transporting an S-idèle class and precomposing the place embedding by
the same isomorphism does not change the restriction to the local field.
The Ext comparisons on the two groups are arbitrary.
-/

noncomputable section

namespace SectionConjecture.Standard

open CategoryTheory Abelian NumberField PartI DiscreteMod TauCeti TauCeti.ContCohomology
  TauCeti.ClassFieldTheory
open scoped TensorProduct

attribute [local instance] fact_prime_of_mem_filter_prime IsAlgClosure.isAlgebraic

variable {K B : Type} [Field K] [NumberField K] [Field B] [CharZero B] [Algebra K B]
  [IsAlgClosure K B] (e : SeparableClosure K ≃ₐ[K] B) (S : Finset ℕ)
  (p : S.filter Nat.Prime) (L : Type) [Field L] [CharZero L] [Algebra K L] [Algebra ℚ_[p] L]
  (ι : B →ₐ[K] AlgebraicClosure L)

local notation "A" => SeparableClosure K
local notation "G" => GalS K B S
local notation "H" => GalS K A S
local notation "φ" => (galSEquiv e S : H →ₜ* G)
local notation "ι₀" => ι.comp e.toAlgHom
local notation "J" => FixedPoints.addSubgroup (ramKernel K B S) (IdeleCoeff B S)
local notation "J₀" => FixedPoints.addSubgroup (ramKernel K A S) (IdeleCoeff A S)

omit [CharZero B] [CharZero L] in
/-- The quotient isomorphism transports the decomposition map for the
composite embedding to that for the given embedding. -/
theorem galSEquiv_decompHomS (g : Field.absoluteGaloisGroup L) :
    galSEquiv e S (decompHomS ι₀ S g) = decompHomS ι S g := by
  have h : decompHom ι g = e.autCongr (decompHom ι₀ g) := by
    apply (decompHom_eq_iff ι g _).mpr
    intro x
    refine (decompHom_spec ι₀ g (e.symm x)).trans ?_
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e.apply_symm_apply]
  exact congrArg (galSMk S) h.symm

omit [IsAlgClosure K B] in
private theorem tensorPlace_change (x : B ⊗[ℚ] ℚ_[p]) :
    tensorPlace K A S p L ι₀
      (Algebra.TensorProduct.map e.symm.toRingHom.toRatAlgHom (AlgHom.id ℚ ℚ_[p]) x) =
      tensorPlace K B S p L ι x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul b a =>
    refine congrArg (fun y ↦ ι y * algebraMap ℚ_[p] (AlgebraicClosure L) a) ?_
    exact e.apply_symm_apply b

omit [IsAlgClosure K B] in
/-- Transporting an idèle and the place embedding together preserves evaluation. -/
theorem idelePlace_idelesSChange (x : J) :
    idelePlace K A S p L ι₀ (idelesSChange e S x).val = idelePlace K B S p L ι x.val := by
  apply Additive.toMul.injective
  apply Units.ext
  exact congrArg (sepClosureEquivAlgClosure L).symm (tensorPlace_change e S p L ι _)

variable [ContinuousSMul (GalS K B S)
    (FixedPoints.addSubgroup (ramKernel K B S) (IdeleCoeff B S))]
  [ContinuousSMul (GalS K (SeparableClosure K) S)
    (FixedPoints.addSubgroup (ramKernel K (SeparableClosure K) S)
      (IdeleCoeff (SeparableClosure K) S))]

private theorem explicitResPlace_change (x : H2 G J) :
    explicitResPlace K A S p L ι₀
        (explicitMap2 G J H J₀ φ (idelesSChange e S).toAddMonoidHom
          continuous_of_discreteTopology (idelesSChange_smul e S) x) =
      explicitResPlace K B S p L ι x := by
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    simp only [explicitResPlace]
    refine congrArg _ (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    let r := (absoluteGaloisGroupRestrictEquiv L).symm
    change idelePlace K A S p L ι₀ (idelesSChange e S
      (z.val (galSEquiv e S (decompHomS ι₀ S (r g)),
        galSEquiv e S (decompHomS ι₀ S (r h))))).val =
      idelePlace K B S p L ι (z.val (decompHomS ι S (r g), decompHomS ι S (r h))).val
    rw [galSEquiv_decompHomS, galSEquiv_decompHomS, idelePlace_idelesSChange]

omit [ContinuousSMul H J₀] in
private theorem resPlace_extToExplicitTwo (c : ExtComparison G)
    (t : Ext (trivialZ G) (idelesS K B S) 2) :
    resPlace K B S p L ι (c.iso 2 J t) =
      unitsRepH2Equiv L (explicitResPlace K B S p L ι (extToExplicitTwo J c t)) := by
  refine Eq.trans ?_ (resPlace_explicit K B S p L ι (extToExplicitTwo J c t))
  exact congrArg (resPlace K B S p L ι)
    ((explicitH2AddEquivContinuousCohomology G J).apply_symm_apply (c.iso 2 J t)).symm

private theorem extToExplicitTwo_idelesExtChange (c : ExtComparison G) (c₀ : ExtComparison H)
    (t : Ext (trivialZ G) (idelesS K B S) 2) :
    extToExplicitTwo J₀ c₀ (idelesExtChange e S t) =
      explicitMap2 G J H J₀ φ (idelesSChange e S).toAddMonoidHom
        continuous_of_discreteTopology (idelesSChange_smul e S) (extToExplicitTwo J c t) :=
  extToExplicitTwo_map J c c₀ φ (idelesSChange e S).toAddMonoidHom (idelesSChange_smul e S) t

/-- Local restriction computes the same class over either global closure. -/
theorem resPlace_idelesExtChange (c : ExtComparison G) (c₀ : ExtComparison H)
    (t : Ext (trivialZ G) (idelesS K B S) 2) :
    resPlace K A S p L ι₀ (c₀.iso 2 J₀ (idelesExtChange e S t)) =
      resPlace K B S p L ι (c.iso 2 J t) := by
  refine (resPlace_extToExplicitTwo S p L ι₀ c₀ (idelesExtChange e S t)).trans ?_
  refine Eq.trans ?_ (resPlace_extToExplicitTwo S p L ι c t).symm
  apply congrArg (unitsRepH2Equiv L)
  exact (congrArg (explicitResPlace K A S p L ι₀)
    (extToExplicitTwo_idelesExtChange e S c c₀ t)).trans
      (explicitResPlace_change e S p L ι (extToExplicitTwo J c t))

end SectionConjecture.Standard
