import SectionConjecture.Foundations.UniformGroups
import SectionConjecture.Standard.GlobalGaloisCohomology
import SectionConjecture.PartI.CohomologySpecialization
import SectionConjecture.PartI.TwistedMeasures
import SectionConjecture.PartI.RegularSpecialization

/-!
# Approximation in the cohomology of a uniform tower

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex lines 191–288). Choose
a basis of the finite free lattice. The completed coefficients are then a
product of copies of the Iwasawa algebra. At a finite level they are a
product of copies of the functions on the quotient with values in `ℚ_p`.
The same matrix acts on the lattice factor at every level.
-/

noncomputable section

namespace SectionConjecture.PartI

open Filter Approximation
open scoped Topology

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]

/-- On every open subgroup, cohomology with finite discrete `p`-primary
coefficients is finite in every degree and vanishes above a uniform bound. -/
def HasFinitePCohomology (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop :=
  ∃ b : ℕ, ∀ (H : OpenSubgroup G) (M : TopRep.{0} ℤ H.toSubgroup),
    Standard.IsFiniteDiscreteRep M → (∃ n : ℕ, Nat.card M = p ^ n) →
      ∀ i : ℕ, Finite (continuousCohomology i M) ∧
        (b < i → Subsingleton (continuousCohomology i M))

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (φ : G →ₜ* Γ)
  (A : G →* Matrix (Fin d) (Fin d) ℤ_[p]) (U : OpenNormalSubgroup Γ)

/-- Specialization of continuous cohomology with a finite free twist in
draft §5, Lemma 5.2. The target carries the same twist extended to `ℚ_p`. -/
def twistedSpecialization (i : ℕ) :=
  cohomologySpecialization (twistMap A (specialize p φ U))
    (twistMap_equivariant A (specialize p φ U) (specialize_equivariant p φ U)) i

/-- Finite-level cohomology modulo the rational span of the specialized classes. -/
abbrev ApproximationQuotient (i : ℕ) :=
  CohomologySpecializationQuotient (twistMap A (specialize p φ U))
    (twistMap_equivariant A (specialize p φ U) (specialize_equivariant p φ U)) i

/-- Draft §5, Lemma 5.2 (`lem:approx`). For a continuous homomorphism
from a profinite group with bounded finite cohomology to a profinite group
with an open normal uniform subgroup `P`, the rational span of the image
of integral Iwasawa cohomology in the cohomology of the finite levels has
codimension `o([Γ : P^{p^j}])`. The finite free twist is expressed in a
basis, with `A` its action. The homomorphism `φ` can have proper image.

The proof passes by Shapiro to the preimage of `P`, constructs a bounded
finite free model, and applies the two rank limits. This lemma needs further decomposition. -/
theorem tendsto_approximation_codimension [CompactSpace G] [TotallyDisconnectedSpace G]
    [T2Space G] [TotallyDisconnectedSpace Γ] [T2Space Γ]
    (hG : HasFinitePCohomology p G) (hA : Continuous A)
    (P : OpenNormalSubgroup Γ) (hP : IsUniform p P.toSubgroup)
    (L : ℕ → OpenNormalSubgroup Γ)
    (hL : ∀ j, (L j).toSubgroup = (powerSubgroup P.toSubgroup (p ^ j)).map P.toSubgroup.subtype)
    (i : ℕ) :
    (∀ j, FiniteDimensional ℚ_[p] (ApproximationQuotient φ A (L j) i)) ∧
      Tendsto (fun j ↦ (Module.finrank ℚ_[p] (ApproximationQuotient φ A (L j) i) : ℝ) /
        Nat.card (Γ ⧸ (L j).toSubgroup)) atTop (𝓝 0) := by
  sorry

end SectionConjecture.PartI
