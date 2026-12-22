import SectionConjecture.Inputs.OpenAI
import SectionConjecture.Inputs.Classical
import SectionConjecture.LogBound.Statement
import SectionConjecture.PartI.PointSection

/-!
# Part I: from the logarithm bound (L) to the section conjecture (draft §§2–9)

The deduction of draft Thm 1.1 (`thm:main6`) from (L) (Thm 1.2, `thm:as6`) and the
openai/math inputs. The chain is: Thm 5.1 → Props 7.2 and 7.4 → Thm 7.5 → Criterion 6.1
→ Prop 9.1 → Cor 9.4 → Thm 1.1. See `blueprint/PartI.md`.
-/

namespace SectionConjecture

/-- **Point sections exist.** A rational place `P` has a point section. The decomposition group
of a place `W` of `Ω` over `P` maps onto `G_K`, with kernel the inertia group of `W` (the
residue field of `W` is `K̄`, that of `P` is `K`). Inertia dies in `π₁`, so lifting into the
decomposition group gives a continuous splitting. This is the definition of the point map
`X(K) → 𝒮(X/K)` in draft §1 (see Stix, *Rational points and arithmetic of fundamental
groups*, LNM 2054). -/
theorem exists_pointSection_of_isRational (K : Type) [Field K] [NumberField K] (F : Type)
    [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) (P : Place K F)
    (hP : P.IsRational) : ∃ s : GaloisSection K F, IsPointSection K F P s :=
  exists_pointSection K F hP

/-- **Injectivity of the point map.** A Galois section is a point section for at most one
rational place. Draft Cor 9.4 (`cor:full`), last sentence: "Injectivity follows by Abel
embedding and Kummer theory on the finitely generated Mordell–Weil group." The Jacobian
comes from `ClassicalInputs.jacobians`; Mordell–Weil is in openai/math. -/
theorem pointSection_injective (ci : ClassicalInputs) (K : Type) [Field K] [NumberField K]
    (F : Type) [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F)
    (s : GaloisSection K F) (P Q : Place K F) (hP : P.IsRational) (hQ : Q.IsRational)
    (hsP : IsPointSection K F P s) (hsQ : IsPointSection K F Q s) : P = Q := by
  sorry

/-- **Surjectivity of the point map** (the heart of Part I). Every Galois section is a point
section of some rational place. Draft Cor 9.4 (`cor:full`) for the full group: the local
section theorem (`OpenAIInputs.pAdicSection`) shows that the section is induced by local points
at the places away from `S₀ = {2}`; Prop 9.1 (`prop:pairtest`), through Criterion 6.1
(`crit:sc`) and hence (L), shows that this family of local points is the diagonal family of a
rational point `x`; Lemma 9.3 (`lem:fibre`) on characteristic covers and compactness give that
the section is the point section of `x`. -/
theorem exists_isRational_pointSection (oai : OpenAIInputs) (ci : ClassicalInputs)
    (hL : LogBound) (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F]
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (s : GaloisSection K F) :
    ∃ P : Place K F, P.IsRational ∧ IsPointSection K F P s := by
  sorry

/-- Part I of the draft: the section conjecture over number fields follows from (L) and the
openai/math and standard inputs. -/
theorem section_conjecture_of_logBound (oai : OpenAIInputs) (ci : ClassicalInputs) (hL : LogBound)
    (K : Type) [Field K] [NumberField K] (F : Type) [Field F] [Algebra K F]
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) : SectionConjectureFor K F := by
  refine ⟨fun s => ?_, fun P hP => exists_pointSection_of_isRational K F hF P hP⟩
  obtain ⟨P, hP, hsP⟩ := exists_isRational_pointSection oai ci hL K F hF hg s
  exact ⟨P, ⟨hP, hsP⟩, fun Q ⟨hQ, hsQ⟩ =>
    (pointSection_injective ci K F hF hg s P Q hP hQ hsP hsQ).symm⟩

end SectionConjecture
