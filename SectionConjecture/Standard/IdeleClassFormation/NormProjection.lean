import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Global.ClassFormation
import SectionConjecture.Standard.IdeleClassFormation.NormCharacters
import SectionConjecture.Standard.IdeleClassFormation.OutsideDescent
import SectionConjecture.Standard.IdeleClassFormation.RayLayer
import SectionConjecture.Standard.IdeleClassFormation.RayPowers

/-!
# Divisibility of projected norms

At an open subgroup U of the Galois group unramified outside S let W be open
normal and killed by all continuous characters into ℤ/n. A norm from the layer
U/W is an n-fold multiple modulo a sufficiently deep ray subgroup. Every
element of that subgroup projects into n times the group of S-idèle classes.
This is the arithmetic input to injectivity of the reciprocity pairing.
-/

noncomputable section

namespace SectionConjecture.Standard

open NumberField PartI IntermediateField QuotientLayer TauCeti TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields

variable (K : Type) [Field K] [NumberField K] (S : Finset ℕ)

local notation "Nₛ" => ramKernel K (SeparableClosure K) S
local notation "q" => ContinuousMonoidHom.quotientMk Nₛ
variable (U : Subgroup (GalS K (SeparableClosure K) S))
  (hU : IsOpen (U : Set (GalS K (SeparableClosure K) S)))
  (W : OpenNormalSubgroup U) {n : ℕ} [NeZero n]

local notation "H" => ground q U hU
local notation "D" => layer q U hU W
local notation "A" => Formation.level (globalFormation K) (H)

omit [NeZero n] in
private theorem exists_nsmul_sub_eq_of_raySubgroup
    (F : IntermediateField K (SeparableClosure K)) [NumberField F]
    (hF : fixedField (H).toSubgroup = F) (hN : Nₛ ≤ F.fixingSubgroup)
    (a : A) (c : IdeleClassGroup (𝓞 F) F) (u : unitsOutsideAt S F)
    (hc : ((ideleClassLevelEquiv hF).symm a).toMul / c ^ n =
      (u.val : IdeleClassGroup (𝓞 F) F)) :
    ∃ b : A, (a - n • b).val = ideleClassCoeffEquivGlobalFormation K
      (ideleClassMk K (unitsOutsideIncl K S (unitsOutsideOf S F hN (.ofMul u)))) := by
  let e := ideleClassLevelEquiv hF
  refine ⟨e (.ofMul c), ?_⟩
  have he : a - n • e (.ofMul c) = e (.ofMul (u.val : IdeleClassGroup (𝓞 F) F)) := by
    apply e.symm.injective
    rw [map_sub, map_nsmul, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact Additive.toMul.injective hc
  exact congrArg Subtype.val he

private theorem exists_nsmul_sub_modulus
    (F : IntermediateField K (SeparableClosure K)) [NumberField F]
    (hF : fixedField (H).toSubgroup = F) (hH : Nₛ ≤ (H).toSubgroup)
    (hW : ∀ χ : U →ₜ* Multiplicative (ZMod n), W.toSubgroup ≤ χ.toMonoidHom.ker)
    (a : A) (ha : a ∈ (D).normSubgroup (globalFormation K)) :
    ∃ (b : A) (c : IdeleClassGroup (𝓞 F) F) (u : unitsOutsideAt S F),
      ((ideleClassLevelEquiv hF).symm (a - n • b)).toMul / c ^ n =
        (u.val : IdeleClassGroup (𝓞 F) F) := by
  obtain ⟨𝔪, hs, hm⟩ := exists_raySubgroup_le_pow_mul_unitsOutsideAt S F n
  obtain ⟨M, hM, hle, hnorm⟩ := exists_ray_levelNorm S F 𝔪 hF hH hs
  have hk : (q).toMonoidHom.ker ≤ M.toSubgroup := fun g hg ↦
    hM ((QuotientGroup.eq_one_iff g).mp (MonoidHom.mem_ker.mp hg))
  obtain ⟨b, hb⟩ := exists_nsmul_sub_mem_range_levelNorm q QuotientGroup.mk_surjective U hU W
    QuotientGroup.isOpenMap_coe hW (globalClassFormation K) a ha M hk hle
  exact ⟨b, hm _ (hnorm _ hb)⟩

/-- A norm from U/W is an n-fold multiple at the ground level up to a class
represented by units away from S. The integer n may be even. -/
theorem exists_nsmul_sub_eq_unitsOutside_of_mem_normSubgroup
    (hW : ∀ χ : U →ₜ* Multiplicative (ZMod n), W.toSubgroup ≤ χ.toMonoidHom.ker)
    (a : A) (ha : a ∈ (D).normSubgroup (globalFormation K)) :
    ∃ (b : A) (u : unitsOutsideLimit K S),
      (a - n • b).val =
        ideleClassCoeffEquivGlobalFormation K (ideleClassMk K (unitsOutsideIncl K S u)) := by
  let F := fixedField (H).toSubgroup
  have : NumberField F := .of_module_finite K _
  have hF : fixedField (H).toSubgroup = F := rfl
  have hH : Nₛ ≤ (H).toSubgroup := by
    intro g hg
    change QuotientGroup.mk g ∈ U
    rw [(QuotientGroup.eq_one_iff g).mpr hg]
    exact U.one_mem
  have hN : Nₛ ≤ F.fixingSubgroup := by
    rw [← toSubgroup_eq_fixingSubgroup_of_fixedField_eq hF]
    exact hH
  obtain ⟨b, c, u, hc⟩ := exists_nsmul_sub_modulus K S U hU W F hF hH hW a ha
  obtain ⟨b', hb'⟩ := exists_nsmul_sub_eq_of_raySubgroup K S U hU F hF hN _ c u hc
  have he : a - n • (b + b') = a - n • b - n • b' := by rw [smul_add, sub_sub]
  exact ⟨b + b', unitsOutsideOf S F hN (.ofMul u), (congrArg Subtype.val he).trans hb'⟩

end SectionConjecture.Standard
