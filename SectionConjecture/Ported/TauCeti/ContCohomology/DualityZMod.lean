/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.Basic

/-!
# Evaluation duality with cyclic coefficients: additions

Ported from `TauCeti/RepresentationTheory/Homological/ContCohomology/Cup/Duality/ZMod.lean` at
TauCeti revision `42c232351753f8efa24db70069ad189c0c6b22a0`: the two results of that file that the
pinned `TauCeti/RepresentationTheory/Homological/ContCohomology/Cup/Duality/Basic.lean` lacks.
For a trivial action on `ZMod n`, `α₁` is bijective exactly when the cup product of multiplication
is a perfect pairing on `H¹(G, ZMod n)`, and `α₀` is bijective as soon as `H²(G, ZMod n) ≃+ ZMod n`.
-/

namespace TauCeti.ContCohomology

universe uG

-- Preferring the ring path keeps a single additive structure on `ZMod n`, so that the module
-- structure of `H²(G, ZMod n)` below is the one its consumers see.
attribute [local instance 2000] Ring.toAddCommGroup

variable {n : ℕ} {G : Type uG} [Group G] [DistribMulAction G (ZMod n)]
  (htriv : ∀ (g : G) (m : ZMod n), g • m = m)
  [TopologicalSpace G] [ContinuousSMul G (ZMod n)] [IsTopologicalGroup G] [NeZero n]

include htriv

/-- **`α₁` at trivial `ZMod n` coefficients is bijective exactly when the cup product of
multiplication is a perfect pairing on `H¹(G, ZMod n)`**: by `dualityMap1_zmod`, `α₁` is
`a ↦ a ⌣ -`, read on `H¹(G, Hom(ZMod n, ZMod n))` through evaluation at `1`. -/
theorem dualityMap1_zmod_bijective_iff :
    Function.Bijective (dualityMap1 G (ZMod n) (ZMod n)) ↔
      Function.Bijective (explicitCup11 G (ZMod n) (ZMod n) (ZMod n) AddMonoidHom.mul
        continuous_mul (smul_mul_smul_of_smul_eq_self htriv)) := by
  have h : ⇑(dualityMap1 G (ZMod n) (ZMod n)) =
      (H1InternalHomZModEquiv htriv).symm.addMonoidHomCongrLeft ∘
        explicitCup11 G (ZMod n) (ZMod n) (ZMod n) AddMonoidHom.mul continuous_mul
          (smul_mul_smul_of_smul_eq_self htriv) :=
    funext fun a => AddMonoidHom.ext fun b => by simp [dualityMap1_zmod htriv]
  rw [h, EquivLike.comp_bijective]

/-- **`α₀` at trivial `ZMod n` coefficients is bijective when `H²(G, ZMod n)` is `ZMod n`**:
under evaluation at `1` it sends `c` to multiplication by `c`, and every additive endomorphism of
`ZMod n` is a multiplication. -/
theorem dualityMap0_zmod_bijective_of_addEquiv (e : H2 G (ZMod n) ≃+ ZMod n) :
    Function.Bijective (dualityMap0 G (ZMod n) (ZMod n)) := by
  -- the class `w` of `H²(G, Hom(ZMod n, ZMod n))` whose invariant is `1`
  let w := (H2InternalHomZModEquiv htriv).symm (e.symm 1)
  have hw : e (H2InternalHomZModEquiv htriv w) = 1 := by
    simp [w]
  constructor
  · intro m m' h
    apply Subtype.ext
    simpa only [dualityMap0_zmod htriv, ZMod.map_smul, hw, smul_eq_mul, mul_one] using
      congrArg e (DFunLike.congr_fun h w)
  · intro f
    refine ⟨⟨e (f w), (FixedPoints.mem_addSubgroup _ _ _).2 fun g => htriv g _⟩,
      AddMonoidHom.ext fun b => e.injective ?_⟩
    -- `b` is `k • w` for the invariant `k` of `b`, so both sides are `k • e (f w)`
    obtain ⟨k, hk⟩ : ∃ k : ℕ, b = k • w := ⟨(e (H2InternalHomZModEquiv htriv b)).val,
      (H2InternalHomZModEquiv htriv).injective (e.injective (by
        simp only [map_nsmul, hw, nsmul_one, ZMod.natCast_zmod_val]))⟩
    rw [dualityMap0_zmod htriv, ZMod.map_smul e, hk]
    simp only [map_nsmul, hw, smul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]

end TauCeti.ContCohomology
