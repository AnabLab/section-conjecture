/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
import all TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient

/-!
# The Herbrand quotient of a quotient representation

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/RepresentationTheory/Homological/TateCohomology/HerbrandQuotient.lean`.
Uses the private hexagon cardinality formula from the pinned version for the two
low-degree finiteness lemmas and the quotient formula.
-/

public section

universe u

open CategoryTheory

namespace TauCeti.TateCohomology

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] [IsCyclic G]

/-- For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of representations of a finite cyclic
group, if the degree-zero Tate cohomology of `X₁` and the degree `-1` Tate cohomology of `X₂` are
finite, then so is the degree `-1` Tate cohomology of `X₃`. -/
theorem finite_tateCohomology_negOne_X₃_of_shortExact {S : ShortComplex (Rep R G)}
    (hS : S.ShortExact) [Finite (tateCohomology S.X₁ 0)] [Finite (tateCohomology S.X₂ (-1))] :
    Finite (tateCohomology S.X₃ (-1)) := by
  obtain ⟨r₁, r₂, s₁, s₂, t₁, t₂, h₁, -, -, h₄, -, h₆⟩ := exists_hexagon_natCard_of_isCyclic hS
  have h1 : Nat.card (tateCohomology S.X₁ 0) ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩
  have h2 : Nat.card (tateCohomology S.X₂ (-1)) ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩
  rw [h₁] at h1
  rw [h₆] at h2
  refine Nat.finite_of_card_ne_zero ?_
  rw [h₄]
  exact mul_ne_zero (right_ne_zero_of_mul h1) (left_ne_zero_of_mul h2)

/-- For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of representations of a finite cyclic
group, if the degree `-1` Tate cohomology of `X₂` and the degree-zero Tate cohomology of `X₃` are
finite, then so is the degree `-1` Tate cohomology of `X₁`. -/
theorem finite_tateCohomology_negOne_X₁_of_shortExact {S : ShortComplex (Rep R G)}
    (hS : S.ShortExact) [Finite (tateCohomology S.X₂ (-1))] [Finite (tateCohomology S.X₃ 0)] :
    Finite (tateCohomology S.X₁ (-1)) := by
  obtain ⟨r₁, r₂, s₁, s₂, t₁, t₂, -, h₂, h₃, -, -, h₆⟩ := exists_hexagon_natCard_of_isCyclic hS
  have h2 : Nat.card (tateCohomology S.X₂ (-1)) ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩
  have h3 : Nat.card (tateCohomology S.X₃ 0) ≠ 0 := Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩
  rw [h₆] at h2
  rw [h₃] at h3
  refine Nat.finite_of_card_ne_zero ?_
  rw [h₂]
  exact mul_ne_zero (right_ne_zero_of_mul h2) (left_ne_zero_of_mul h3)

/-- **The Herbrand quotient of a quotient.** For a short exact sequence
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of representations of a finite cyclic group in which `X₁` has finite
Tate cohomology and `X₂` has finite Tate cohomology in degree `-1`, the Herbrand quotient of `X₃`
is the quotient of those of `X₂` and `X₁`. -/
theorem herbrandQuotient_eq_div_of_shortExact {S : ShortComplex (Rep R G)} (hS : S.ShortExact)
    [Finite (tateCohomology S.X₁ 0)] [Finite (tateCohomology S.X₁ (-1))]
    [Finite (tateCohomology S.X₂ (-1))] :
    herbrandQuotient S.X₃ = herbrandQuotient S.X₂ / herbrandQuotient S.X₁ := by
  have := finite_tateCohomology_negOne_X₃_of_shortExact hS
  have h₁ : herbrandQuotient S.X₁ ≠ 0 := by
    rw [Ne, herbrandQuotient_eq_zero_iff, not_or, not_infinite_iff_finite, not_infinite_iff_finite]
    exact ⟨inferInstance, inferInstance⟩
  rw [herbrandQuotient_eq_mul_of_shortExact hS, mul_div_cancel_left₀ _ h₁]

end TauCeti.TateCohomology
