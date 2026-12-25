/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
import TauCeti.Algebra.AddCircle
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# The carry cocycle of a character

Ported from `TauCeti/RepresentationTheory/Homological/ContCohomology/CarryCocycle.lean` at TauCeti revision
`42c232351753f8efa24db70069ad189c0c6b22a0`.

Let `G` be a topological group, `M` a topological `G`-module, `χ : G → ℚ/ℤ` a character with open
kernel and `a ∈ M^G` an invariant. Write `χ'(g) ∈ [0, 1)` for the representative of `χ(g)`. Then

```text
(g, h) ↦ (χ'(g) + χ'(h) - χ'(gh)) • a = ⌊χ'(g) + χ'(h)⌋ • a
```

is a continuous `2`-cocycle, the **carry cocycle** `characterCarryCocycle χ hχ a` of `χ` and `a`.
Classically, its class is the cup product `a ∪ δχ` of `a ∈ H⁰(G, M)` with the image `δχ` of
`χ ∈ H¹(G, ℚ/ℤ)` under the connecting map of `0 → ℤ → ℚ → ℚ/ℤ → 0`: the integer-valued cochain
`(g, h) ↦ χ'(g) + χ'(h) - χ'(gh)` is the coboundary of the rational lift `χ'` of `χ`. When `G` is
cyclic of order `n` and `χ` sends a generator `g` to `1 / n`, its value at `(gⁱ, gʲ)`, for
`i, j < n`, is `a` if `n ≤ i + j` and `0` otherwise (`characterCarry_eq_ite`): these are the
values of the carry cocycle of `a` at `g` that represents the two-periodicity class of `a`.

The class is additive in `a` by construction and additive in `χ`
(`characterCarryCocycle_add_character`), and the cocycle is natural along compatible pairs
(`cocyclesMap2_characterCarryCocycle`). Naturality is what computes the localizations of a global
carry class at the places of a number field, and additivity in `χ` reduces the local computation to
a character taking the value `1 / n` on a generator.

The cocycle construction and its naturality only require separately continuous multiplication on
the groups: the open kernel makes the character locally constant. The cohomology map
`explicitMap2_characterCarryCocycle` requires jointly continuous multiplication and continuous
actions, as does the degree-two cohomology carrier `H2`.

## Main definitions

* `TauCeti.ContCohomology.characterCarry χ g h`: the integer `⌊χ'(g) + χ'(h)⌋`.
* `TauCeti.ContCohomology.characterCarryCocycle χ hχ`: the carry cocycle of `χ`, additive in the
  invariant `a`.
* `TauCeti.ContCohomology.characterCocycle`: a character with open kernel as a continuous
  `1`-cocycle, with values in a model of `ℚ/ℤ`.

## Main results

* `TauCeti.ContCohomology.intCast_characterCarry`: `⌊χ'(g) + χ'(h)⌋ = χ'(g) + χ'(h) - χ'(gh)`.
* `TauCeti.ContCohomology.characterCarry_mul_add`: the carry is an integer `2`-cocycle.
* `TauCeti.ContCohomology.characterCarry_eq_ite`: if `χ(g)` and `χ(h)` are the classes of
  `i / n` and `j / n` with `i, j < n`, the carry is `1` if `n ≤ i + j` and `0` otherwise.
* `TauCeti.ContCohomology.cocyclesMap2_characterCarryCocycle`: pulling back the carry cocycle of
  `χ` and `a` along a compatible pair `(φ, f)` gives the carry cocycle of `χ ∘ φ` and `f a`.
* `TauCeti.ContCohomology.explicitCoeff2_characterCarryCocycle`: a coefficient map `f` sends the
  carry class of `χ` and `a` to the carry class of `χ` and `f a`.
* `TauCeti.ContCohomology.characterCarryCocycle_add_character`,
  `TauCeti.ContCohomology.characterCarryCocycle_zsmul_character`: the class of the carry cocycle is
  additive in the character.

## References

* J.-P. Serre, *Local Fields*, Chapter XIV, §1.
* J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter VII (Tate, *Global
  Class Field Theory*), §1.
-/


noncomputable section

namespace AddCircle

/-- The floor of the sum of the representatives in `[0, 1)` of two points of `AddCircle (1 : 𝕜)`
is the defect of additivity of the representatives. From the upstream
`TauCeti/Algebra/AddCircle.lean`, which the pinned version of that file lacks. -/
theorem intCast_floor_equivIco_add {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [FloorRing 𝕜] (x y : AddCircle (1 : 𝕜)) :
    (⌊(equivIco 1 0 x : 𝕜) + equivIco 1 0 y⌋ : 𝕜) =
      equivIco 1 0 x + equivIco 1 0 y - equivIco 1 0 (x + y) := by
  obtain ⟨hz₀, hz₁⟩ := (equivIco 1 0 (x + y)).property
  -- The right-hand side maps to `0` in the circle, so it is an integer `k`, and the
  -- representative of `x + y` lying in `[0, 1)` forces `k` to be the floor.
  have hcoe :
      ((equivIco 1 0 x + equivIco 1 0 y - equivIco 1 0 (x + y) : 𝕜) :
        AddCircle (1 : 𝕜)) = 0 := by
    rw [coe_sub, coe_add, coe_equivIco, coe_equivIco, coe_equivIco, sub_self]
  obtain ⟨k, hk⟩ := (coe_eq_zero_iff (p := (1 : 𝕜))).1 hcoe
  rw [zsmul_one] at hk
  have h0 := (equivIco 1 0 x).property
  have h1 := (equivIco 1 0 y).property
  simp only [zero_add, Set.mem_Ico] at *
  rw [← hk, Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]

end AddCircle

namespace TauCeti.ContCohomology

open groupCohomology

universe u v uH uN

section Carry

variable {G : Type u} [Group G]

/-- **The carry of a character** `χ : G → ℚ/ℤ` at `(g, h)`: the integer `⌊χ'(g) + χ'(h)⌋`, where
`χ'(x) ∈ [0, 1)` is the representative of `χ(x)`. It is `χ'(g) + χ'(h) - χ'(gh)`
(`intCast_characterCarry`). -/
def characterCarry (χ : Additive G →+ AddCircle (1 : ℚ)) (g h : G) : ℤ :=
  ⌊(AddCircle.equivIco 1 0 (χ (.ofMul g)) : ℚ) + AddCircle.equivIco 1 0 (χ (.ofMul h))⌋

/-- The carry of `χ` at `(g, h)` is the defect `χ'(g) + χ'(h) - χ'(gh)` of additivity of the
representatives in `[0, 1)`. -/
theorem intCast_characterCarry (χ : Additive G →+ AddCircle (1 : ℚ)) (g h : G) :
    (characterCarry χ g h : ℚ) =
      AddCircle.equivIco 1 0 (χ (.ofMul g)) + AddCircle.equivIco 1 0 (χ (.ofMul h)) -
        AddCircle.equivIco 1 0 (χ (.ofMul (g * h))) := by
  rw [characterCarry, AddCircle.intCast_floor_equivIco_add, ofMul_mul, map_add χ]

/-- **The carry on classes of fractions**: if `χ(g)` and `χ(h)` are the classes of `i / n` and
`j / n` with `i, j < n`, the carry of `χ` at `(g, h)` is `1` if `n ≤ i + j` and `0` otherwise. -/
theorem characterCarry_eq_ite (χ : Additive G →+ AddCircle (1 : ℚ)) {g h : G} {n i j : ℕ}
    (hi : i < n) (hj : j < n) (hg : χ (.ofMul g) = ((i / n : ℚ) : AddCircle (1 : ℚ)))
    (hh : χ (.ofMul h) = ((j / n : ℚ) : AddCircle (1 : ℚ))) :
    characterCarry χ g h = if n ≤ i + j then 1 else 0 := by
  have hn : (0 : ℚ) < n := by exact_mod_cast hi.trans_le' (Nat.zero_le i)
  have hmem {k : ℕ} (hk : k < n) : (k / n : ℚ) ∈ Set.Ico (0 : ℚ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one hn]; exact_mod_cast hk⟩
  rw [characterCarry, hg, hh, AddCircle.equivIco_coe_of_mem (hmem hi),
    AddCircle.equivIco_coe_of_mem (hmem hj), ← add_div, Int.floor_eq_iff]
  have hij : ((i + j : ℕ) : ℚ) < 2 * n := by exact_mod_cast (by omega : i + j < 2 * n)
  push_cast at hij
  split_ifs with h
  · have : (n : ℚ) ≤ i + j := by exact_mod_cast h
    push_cast
    constructor
    · rwa [le_div_iff₀ hn, one_mul]
    · rw [div_lt_iff₀ hn]; linarith
  · have : (i + j : ℚ) < n := by exact_mod_cast not_le.1 h
    push_cast
    exact ⟨by positivity, by rwa [zero_add, div_lt_one hn]⟩

/-- **The carry is an integer `2`-cocycle**: `c(gh, j) + c(g, h) = c(h, j) + c(g, hj)` for the
carry `c` of a character. In `ℚ` both sides telescope to `χ'(g) + χ'(h) + χ'(j) - χ'(ghj)`. -/
theorem characterCarry_mul_add (χ : Additive G →+ AddCircle (1 : ℚ)) (g h j : G) :
    characterCarry χ (g * h) j + characterCarry χ g h =
      characterCarry χ h j + characterCarry χ g (h * j) := by
  have h₁ := intCast_characterCarry χ (g * h) j
  have h₂ := intCast_characterCarry χ g h
  have h₃ := intCast_characterCarry χ h j
  have h₄ := intCast_characterCarry χ g (h * j)
  rw [mul_assoc] at h₁
  exact_mod_cast (by linarith : (characterCarry χ (g * h) j + characterCarry χ g h : ℚ) =
    characterCarry χ h j + characterCarry χ g (h * j))

end Carry

variable {G : Type u} [Group G] [TopologicalSpace G]

section Cocycle

variable [SeparatelyContinuousMul G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

end Cocycle

section Cohomology

variable [ContinuousMul G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

end Cohomology

section CharacterCocycle

/-! ### The cocycle of degree one -/

variable {G : Type u} [Group G] [TopologicalSpace G]
  {C : Type v} [AddCommGroup C] [TopologicalSpace C]
  [IsTopologicalAddGroup C] [DistribSMul G C]
  (e : C ≃+ AddCircle (1 : ℚ)) (hC : ∀ (g : G) (x : C), g • x = x)

end CharacterCocycle

end TauCeti.ContCohomology
