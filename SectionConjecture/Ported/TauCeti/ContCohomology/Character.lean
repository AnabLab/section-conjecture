/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/

import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.Topology.Algebra.Group.LocallyConstant
import SectionConjecture.Ported.TauCeti.ClassFieldTheory.Formation.Character

/-!
# The carry cocycle of an additive character

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/RepresentationTheory/Homological/ContCohomology/CarryCocycle.lean`.
Continues the excerpts in `ContCohomology.CarryCocycle` and
`ClassFieldTheory.Formation.Character` with local constancy, additivity and
naturality of the cocycle. The lemmas on open kernels come from
`TauCeti/Topology/Algebra/Group/LocallyConstant.lean` at the same revision.
Uses the earlier ports without the module system.
-/

noncomputable section

namespace AddMonoidHom

variable {G A : Type*} [AddGroup G] [TopologicalSpace G] [SeparatelyContinuousAdd G]

/-- An additive homomorphism with open kernel is locally constant. -/
theorem isLocallyConstant_of_isOpen_ker [AddZeroClass A] (χ : G →+ A)
    (hχ : IsOpen (χ.ker : Set G)) : IsLocallyConstant (χ : G → A) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  -- Near `x`, the difference `-x + y` lies in the open kernel.
  have hopen : IsOpen ((fun y : G ↦ -x + y) ⁻¹' (χ.ker : Set G)) :=
    hχ.preimage (continuous_id.const_add (-x))
  filter_upwards [hopen.mem_nhds (by simp)] with y hy
  exact χ.eq_iff.mpr hy

/-- The kernel of an integer multiple of an additive homomorphism with open kernel is open. -/
theorem isOpen_ker_zsmul [AddCommGroup A] (χ : G →+ A)
    (hχ : IsOpen (χ.ker : Set G)) (k : ℤ) :
    IsOpen ((k • χ).ker : Set G) :=
  AddSubgroup.isOpen_mono (fun x hx ↦ by simp_all) hχ

end AddMonoidHom

namespace TauCeti.ContCohomology

open _root_.groupCohomology

universe u v uH uN

section Carry

variable {G : Type u} [Group G]

/-- The zero character has no carries. -/
@[simp]
theorem characterCarry_zero (g h : G) :
    characterCarry (0 : Additive G →+ AddCircle (1 : ℚ)) g h = 0 := by
  have h0 := AddCircle.equivIco_coe_of_mem (p := (1 : ℚ)) (a := 0) (y := 0) ⟨le_rfl, by norm_num⟩
  rw [AddCircle.coe_zero] at h0
  simp [characterCarry, h0]

end Carry

variable {G : Type u} [Group G] [TopologicalSpace G]

section Cocycle

variable [SeparatelyContinuousMul G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

/-- The carry of a character with open kernel is locally constant on `G × G`. -/
private theorem isLocallyConstant_characterCarry {χ : Additive G →+ AddCircle (1 : ℚ)}
    (hχ : IsOpen (χ.ker : Set (Additive G))) :
    IsLocallyConstant fun p : G × G ↦ characterCarry χ p.1 p.2 :=
  ((χ.isLocallyConstant_of_isOpen_ker hχ).comp_continuous
    (continuous_ofMul.comp continuous_fst)).comp₂
    ((χ.isLocallyConstant_of_isOpen_ker hχ).comp_continuous
      (continuous_ofMul.comp continuous_snd)) fun x y ↦
      ⌊(AddCircle.equivIco 1 0 x : ℚ) + AddCircle.equivIco 1 0 y⌋

/-- The carry cochain of a character and an invariant is a continuous `2`-cocycle. -/
private theorem characterCarry_smul_mem_Z2 {χ : Additive G →+ AddCircle (1 : ℚ)}
    (hχ : IsOpen (χ.ker : Set (Additive G))) (a : H0 G M) :
    (fun p : G × G ↦ characterCarry χ p.1 p.2 • (a : M)) ∈ Z2 G M := by
  refine mem_Z2_iff.2
    ⟨((isLocallyConstant_characterCarry hχ).comp fun k : ℤ ↦ k • (a : M)).continuous,
      fun g h j ↦ ?_⟩
  have hfix : g • (a : M) = a := (FixedPoints.mem_addSubgroup G M a).1 a.2 g
  simp only [smul_comm g _ (a : M), hfix, ← add_smul, characterCarry_mul_add]

/-- **The carry cocycle of a character** `χ : G → ℚ/ℤ` with open kernel and an invariant
`a ∈ M^G`: the continuous `2`-cocycle `(g, h) ↦ ⌊χ'(g) + χ'(h)⌋ • a`, where `χ'(x) ∈ [0, 1)`
represents `χ(x)` (`characterCarryCocycle_apply`). It is additive in `a`. -/
def characterCarryCocycle (χ : Additive G →+ AddCircle (1 : ℚ))
    (hχ : IsOpen (χ.ker : Set (Additive G))) : H0 G M →+ Z2 G M where
  toFun a := ⟨_, characterCarry_smul_mem_Z2 hχ a⟩
  map_zero' := Subtype.ext (funext fun _ ↦ smul_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ smul_add _ _ _)

/-- The value of the carry cocycle of `χ` and `a` at `(g, h)` is the carry of `χ` times `a`. -/
@[simp]
theorem characterCarryCocycle_apply (χ : Additive G →+ AddCircle (1 : ℚ))
    (hχ : IsOpen (χ.ker : Set (Additive G))) (a : H0 G M) (g h : G) :
    (characterCarryCocycle χ hχ a : G × G → M) (g, h) = characterCarry χ g h • (a : M) :=
  (rfl)

/-- **Naturality of the carry cocycle.** Pulling back the carry cocycle of `χ` and `a` along a
compatible pair `(φ, f)` gives the carry cocycle of `χ ∘ φ` and `f a`. -/
theorem cocyclesMap2_characterCarryCocycle {H : Type uH} [Group H] [TopologicalSpace H]
    [SeparatelyContinuousMul H] {N : Type uN} [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction H N] (φ : H →ₜ* G) (f : M →+ N)
    (hf : Continuous f) (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (χ : Additive G →+ AddCircle (1 : ℚ)) (hχ : IsOpen (χ.ker : Set (Additive G))) (a : H0 G M) :
    cocyclesMap2 G M H N φ f hf hequiv (characterCarryCocycle χ hχ a) =
      characterCarryCocycle (χ.comp (φ : H →* G).toAdditive)
        (by rw [← AddMonoidHom.comap_ker, AddSubgroup.coe_comap]
            exact hχ.preimage (continuous_ofMul.comp (φ.continuous.comp continuous_toMul)))
        (explicitMap0 G M φ f hequiv a) := by
  refine Subtype.ext (funext fun ⟨h, k⟩ ↦ ?_)
  simp [cocyclesMap2_apply, characterCarryCocycle_apply, map_zsmul]
  rfl

/-- **The class of the carry cocycle is additive in the character.** The carry cocycles of
`χ₁ + χ₂`, `χ₁` and `χ₂` differ by the coboundary of `g ↦ ⌊χ₁'(g) + χ₂'(g)⌋ • a`. The classes are
read in the quotient of `Z²` by the continuous coboundaries lying in `Z²`, which is `H2 G M`
whenever the latter is defined. -/
theorem characterCarryCocycle_add_character
    {χ₁ χ₂ : Additive G →+ AddCircle (1 : ℚ)}
    (hχ₁ : IsOpen (χ₁.ker : Set (Additive G))) (hχ₂ : IsOpen (χ₂.ker : Set (Additive G)))
    (a : H0 G M) :
    (characterCarryCocycle (χ₁ + χ₂) (AddSubgroup.isOpen_mono (H₁ := χ₁.ker ⊓ χ₂.ker)
      (fun _ hx ↦ by simp_all [AddSubgroup.mem_inf]) (hχ₁.inter hχ₂)) a :
        Z2 G M ⧸ (B2 G M).addSubgroupOf (Z2 G M)) =
      characterCarryCocycle χ₁ hχ₁ a + characterCarryCocycle χ₂ hχ₂ a := by
  rw [← QuotientAddGroup.mk_add, H2pi_eq_iff]
  -- The primitive is `g ↦ -e(g) • a`, with `e(g) = ⌊χ₁'(g) + χ₂'(g)⌋`.
  let e : G → ℤ := fun g ↦
    ⌊(AddCircle.equivIco 1 0 (χ₁ (.ofMul g)) : ℚ) + AddCircle.equivIco 1 0 (χ₂ (.ofMul g))⌋
  have he (g : G) : (e g : ℚ) = AddCircle.equivIco 1 0 (χ₁ (.ofMul g)) +
      AddCircle.equivIco 1 0 (χ₂ (.ofMul g)) -
        AddCircle.equivIco 1 0 ((χ₁ + χ₂) (.ofMul g)) :=
    AddCircle.intCast_floor_equivIco_add _ _
  have hfix (g : G) : g • (a : M) = a := (FixedPoints.mem_addSubgroup G M a).1 a.2 g
  refine mem_B2_iff.2 ⟨fun g ↦ (-e g) • (a : M),
    ((((χ₁.isLocallyConstant_of_isOpen_ker hχ₁).comp_continuous continuous_ofMul).comp₂
      ((χ₂.isLocallyConstant_of_isOpen_ker hχ₂).comp_continuous continuous_ofMul) fun x y ↦
      (-⌊(AddCircle.equivIco 1 0 x : ℚ) + AddCircle.equivIco 1 0 y⌋) • (a : M))).continuous,
    funext fun p ↦ ?_⟩
  obtain ⟨g, h⟩ := p
  -- The integer identity behind the coboundary, checked in `ℚ`.
  have key : -e h - -e (g * h) + -e g = characterCarry (χ₁ + χ₂) g h -
      (characterCarry χ₁ g h + characterCarry χ₂ g h) := by
    have h₁ := intCast_characterCarry (χ₁ + χ₂) g h
    have h₂ := intCast_characterCarry χ₁ g h
    have h₃ := intCast_characterCarry χ₂ g h
    have h₄ := he g
    have h₅ := he h
    have h₆ := he (g * h)
    exact_mod_cast (by linarith : (-e h - -e (g * h) + -e g : ℚ) = characterCarry (χ₁ + χ₂) g h -
      (characterCarry χ₁ g h + characterCarry χ₂ g h))
  simp only [d1_apply, hfix, smul_comm g _ (a : M), AddSubgroup.coe_add, Pi.sub_apply,
    Pi.add_apply, characterCarryCocycle_apply, ← sub_smul, ← add_smul, ← add_smul, key]

/-- The carry cocycle of the zero character vanishes. -/
@[simp]
theorem characterCarryCocycle_zero_character (a : H0 G M) :
    characterCarryCocycle 0 (by simp) a = 0 :=
  Subtype.ext (funext fun ⟨_, _⟩ ↦ by simp)

/-- **The class of the carry cocycle is additive in the character**: integer multiples. -/
theorem characterCarryCocycle_zsmul_character
    {χ : Additive G →+ AddCircle (1 : ℚ)} (hχ : IsOpen (χ.ker : Set (Additive G))) (k : ℤ)
    (a : H0 G M) :
    (characterCarryCocycle (k • χ) (AddSubgroup.isOpen_mono (fun _ hx ↦ by simp_all) hχ) a :
        Z2 G M ⧸ (B2 G M).addSubgroupOf (Z2 G M)) =
      k • (characterCarryCocycle χ hχ a : Z2 G M ⧸ (B2 G M).addSubgroupOf (Z2 G M)) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h := characterCarryCocycle_add_character (χ.isOpen_ker_zsmul hχ i) hχ a
    simp only [add_zsmul, one_zsmul]
    rw [h, ih]
  | pred i ih =>
    have h := characterCarryCocycle_add_character (χ.isOpen_ker_zsmul hχ (-i - 1)) hχ a
    simp only [sub_zsmul, one_zsmul, neg_add_cancel_right] at h ⊢
    rw [eq_add_neg_iff_add_eq, ← h, ih]

end Cocycle

section Cohomology

variable [ContinuousMul G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

/-- **Naturality of the carry class.** Pulling back the cohomology class of the carry cocycle of
`χ` and `a` along a compatible pair `(φ, f)` gives the carry class of `χ ∘ φ` and `f a`.

This is the degree-two cohomology form of `cocyclesMap2_characterCarryCocycle`. -/
theorem explicitMap2_characterCarryCocycle {H : Type uH} [Group H] [TopologicalSpace H]
    [ContinuousMul H] [ContinuousSMul G M]
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction H N] [ContinuousSMul H N]
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (χ : Additive G →+ AddCircle (1 : ℚ)) (hχ : IsOpen (χ.ker : Set (Additive G)))
    (a : H0 G M) :
    explicitMap2 G M H N φ f hf hequiv (characterCarryCocycle χ hχ a : H2 G M) =
      (characterCarryCocycle (χ.comp (φ : H →* G).toAdditive)
        (by rw [← AddMonoidHom.comap_ker, AddSubgroup.coe_comap]
            exact hχ.preimage (continuous_ofMul.comp (φ.continuous.comp continuous_toMul)))
        (explicitMap0 G M φ f hequiv a) : H2 H N) := by
  rw [explicitMap2_mk, cocyclesMap2_characterCarryCocycle]

/-- **A carry class pulled back to a coefficient where its invariant vanishes is zero**: if the
compatible pair `(φ, f)` sends the invariant `a` to `0`, it sends the carry class of `χ` and `a` to
`0`. -/
theorem explicitMap2_characterCarryCocycle_eq_zero {H : Type uH} [Group H] [TopologicalSpace H]
    [ContinuousMul H] [ContinuousSMul G M]
    {N : Type uN} [AddCommGroup N] [TopologicalSpace N]
    [IsTopologicalAddGroup N] [DistribMulAction H N] [ContinuousSMul H N]
    (φ : H →ₜ* G) (f : M →+ N) (hf : Continuous f)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (χ : Additive G →+ AddCircle (1 : ℚ)) (hχ : IsOpen (χ.ker : Set (Additive G)))
    (a : H0 G M) (ha : f a = 0) :
    explicitMap2 G M H N φ f hf hequiv (characterCarryCocycle χ hχ a : H2 G M) = 0 := by
  rw [explicitMap2_characterCarryCocycle]
  generalize hz : explicitMap0 G M (φ : H →* G) f hequiv a = z
  obtain rfl : z = 0 := Subtype.ext (by rw [← hz]; exact ha)
  rw [map_zero]
  rfl

end Cohomology

end TauCeti.ContCohomology
