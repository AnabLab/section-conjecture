/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex, Claude
-/
module

public import SectionConjecture.Ported.TauCeti.TateCohomology.Quotient
import SectionConjecture.Ported.TauCeti.TateCohomology.Finite

/-!
# Multiplicativity of Herbrand quotients up to a finite cokernel

Ported from the TauCetiProject/TauCeti repository at
`e4721ea70b3301070d39323ed3a4791b423c9e3b`, file
`TauCeti/RepresentationTheory/Homological/TateCohomology/HerbrandQuotient.lean`.
Only the finite-cokernel lemma is needed, with the earlier finiteness and quotient ports.
-/

public section

open CategoryTheory Limits

universe u

namespace TauCeti.TateCohomology

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] [IsCyclic G]

/-- **Multiplicativity along a sequence with finite cokernel.** Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃` be an
exact sequence of representations of a finite cyclic group whose last map has finite cokernel,
and suppose that `X₁` and `X₃` have finite Tate cohomology in degree `-1`. Then
`h(X₂) = h(X₁) · h(X₃)`: the image of `X₂ ⟶ X₃` has finite index in `X₃`, so it has the Herbrand
quotient of `X₃`, and `0 ⟶ X₁ ⟶ X₂ ⟶ image ⟶ 0` is short exact. -/
theorem herbrandQuotient_eq_mul_of_exact_of_finite_cokernel {S : ShortComplex (Rep R G)}
    (hS : S.Exact) [Mono S.f] [Finite ↑(cokernel S.g)] [Finite (tateCohomology S.X₁ (-1))]
    [Finite (tateCohomology S.X₃ (-1))] :
    herbrandQuotient S.X₂ = herbrandQuotient S.X₁ * herbrandQuotient S.X₃ := by
  -- the image of `S.g` sits in the short exact sequence `X₁ ⟶ X₂ ⟶ image S.g`
  let T : ShortComplex (Rep R G) := ShortComplex.mk S.f (factorThruImage S.g) <| by
    rw [← cancel_mono (image.ι S.g), Category.assoc, image.fac, S.zero, Limits.zero_comp]
  let φ : T ⟶ S := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := image.ι S.g }
  have hT : T.ShortExact :=
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hS
      mono_f := inferInstanceAs (Mono S.f) }
  -- and it has finite index in `X₃`, the cokernel of its inclusion being that of `S.g`
  have : Finite ↑(cokernel (image.ι S.g)) :=
    Finite.of_equiv _ ((forget₂ (Rep R G) (ModuleCat R)).mapIso
      (cokernelImageι S.g)).toLinearEquiv.toEquiv.symm
  have hU := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact (image.ι S.g))
    (inferInstanceAs (Mono (image.ι S.g))) (inferInstanceAs (Epi (cokernel.π (image.ι S.g))))
  -- the terms of `cokernelSequence` are `image S.g`, `S.X₃` and the cokernel by definition,
  -- which instance search does not see through
  have : Finite (tateCohomology (ShortComplex.cokernelSequence (image.ι S.g)).X₂ (-1)) :=
    inferInstanceAs (Finite (tateCohomology S.X₃ (-1)))
  have : Finite (tateCohomology (ShortComplex.cokernelSequence (image.ι S.g)).X₃ 0) :=
    inferInstanceAs (Finite (tateCohomology (cokernel (image.ι S.g)) 0))
  have : Finite (tateCohomology (image S.g) (-1)) :=
    finite_tateCohomology_negOne_X₁_of_shortExact (S := ShortComplex.cokernelSequence _) hU
  have h : herbrandQuotient S.X₂ = herbrandQuotient S.X₁ * herbrandQuotient (image S.g) :=
    herbrandQuotient_eq_mul_of_shortExact hT
  rw [h, herbrandQuotient_eq_of_mono_of_finite_cokernel (image.ι S.g)]

end TauCeti.TateCohomology
