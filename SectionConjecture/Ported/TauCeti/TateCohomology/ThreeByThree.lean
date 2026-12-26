/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import SectionConjecture.Ported.TauCeti.Algebra.Homology.ThreeByThree
public import TauCeti.RepresentationTheory.Homological.TateCohomology.HomologySequence

/-!
# Anticommutativity in Tate cohomology

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/RepresentationTheory/Homological/TateCohomology/HomologySequence.lean`.
Only the sign rule is ported here.
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- **The connecting maps of a `3 × 3` diagram anticommute in Tate cohomology.** Let `D` be a
`3 × 3` diagram of representations, presented as a short complex `D.X₁ ⟶ D.X₂ ⟶ D.X₃` of short
complexes, all of whose rows `D.Xᵢ` and columns `D.map π_j` are short exact. Then the two composites
of connecting maps `Ĥⁿ(G, X₃₃) ⟶ Ĥⁿ⁺²(G, X₁₁)`, through the third row and the first column, and
through the third column and the first row, differ by a sign. -/
theorem δ_comp_δ_eq_neg (D : ShortComplex (ShortComplex (Rep k G)))
    (h₁ : D.X₁.ShortExact) (h₂ : D.X₂.ShortExact) (h₃ : D.X₃.ShortExact)
    (h₁' : (D.map ShortComplex.π₁).ShortExact) (h₂' : (D.map ShortComplex.π₂).ShortExact)
    (h₃' : (D.map ShortComplex.π₃).ShortExact) (n : ℤ) :
    _root_.TateCohomology.δ h₃ n ≫ _root_.TateCohomology.δ h₁' (n + 1) =
      -(_root_.TateCohomology.δ h₃' n ≫ _root_.TateCohomology.δ h₁ (n + 1)) := by
  -- The image of `D` under the Tate complex functor, a `3 × 3` diagram of cochain complexes.
  let F := (tateComplexFunctor k G).mapShortComplex
  let D' := ShortComplex.mk (F.map D.f) (F.map D.g) (by
    rw [← F.map_comp, D.zero]
    apply ShortComplex.hom_ext <;> exact (tateComplexFunctor k G).map_zero _ _)
  have hh₁ : D'.X₁.ShortExact := _root_.TateCohomology.map_tateComplexFunctor_shortExact h₁
  have hh₂ : D'.X₂.ShortExact := _root_.TateCohomology.map_tateComplexFunctor_shortExact h₂
  have hh₃ : D'.X₃.ShortExact := _root_.TateCohomology.map_tateComplexFunctor_shortExact h₃
  have hh₁' : (D'.map ShortComplex.π₁).ShortExact :=
    _root_.TateCohomology.map_tateComplexFunctor_shortExact h₁'
  have hh₂' : (D'.map ShortComplex.π₂).ShortExact :=
    _root_.TateCohomology.map_tateComplexFunctor_shortExact h₂'
  have hh₃' : (D'.map ShortComplex.π₃).ShortExact :=
    _root_.TateCohomology.map_tateComplexFunctor_shortExact h₃'
  -- Restate each Tate connecting map as the one of `D'`, so that matching the two statements does
  -- not have to unfold the Tate complex functor through the composites.
  have e₃ : _root_.TateCohomology.δ h₃ n = hh₃.δ n (n + 1) rfl := rfl
  have e₁' : _root_.TateCohomology.δ h₁' (n + 1) = hh₁'.δ (n + 1) (n + 1 + 1) rfl := rfl
  have e₃' : _root_.TateCohomology.δ h₃' n = hh₃'.δ n (n + 1) rfl := rfl
  have e₁ : _root_.TateCohomology.δ h₁ (n + 1) = hh₁.δ (n + 1) (n + 1 + 1) rfl := rfl
  rw [e₃, e₁', e₃', e₁]
  exact HomologicalComplex.HomologySequence.δ_comp_δ_eq_neg D' hh₁ hh₂ hh₃ hh₁' hh₂' hh₃'
    n (n + 1) (n + 1 + 1) rfl rfl

end TauCeti.TateCohomology
