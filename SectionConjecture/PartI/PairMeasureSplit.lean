import SectionConjecture.PartI.PairMeasure
import SectionConjecture.PartI.SplitFactor

/-!
# The measure `μ` is a pairing measure

The measure `pairMeasure` of a local class `d` and a global class `c` (P5, `PairMeasure.lean`)
satisfies `IsPairingMeasure` (`SplitFactor.lean`), the hypothesis on `μ` in Lemma 5.4
(`splitfactor`): at every level `U` and `x ∈ Γ/U`, its coefficient is `tr(d_U ⌣ c_U)` for the
pairing `dotLevel … U x` (draft §5, splitglobal.tex l.414–426). The coefficient of `pairMeasure`
is the trace of the coordinate at `x` of the cup product for `measurePairing`, and that coordinate
is the cup product for `dotLevel … U x` (`measureBil_eq_dotLevel`, cup naturality).
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti
open scoped Semidirect

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  (S : Finset ℕ) (p : ℕ) [Fact p.Prime]
  {ρ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ContinuousOut (GeomProP K F p)}
  (k : Type) [Field k] [Algebra K k]
  (ι : Kbar K F →ₐ[K] AlgebraicClosure k)
  (s : AbelianSplitting ρ) (χ : PartI.GalS K (Kbar K F) (S : Set ℕ) →* ℤ_[p]ˣ)
  [∀ U : OpenNormalSubgroup (Gamma ρ), Finite (Gamma ρ ⧸ U.toSubgroup)]
  [∀ U : OpenNormalSubgroup (Gamma (ρ.comp (localGalHom S k ι))),
    Finite (Gamma (ρ.comp (localGalHom S k ι)) ⧸ U.toSubgroup)]
  (tr : continuousCohomology (2 + 2)
    (intTwistRep (ρ.comp (localGalHom S k ι)) p (χ.comp (localGalHom S k ι)) 2) →ₗ[ℤ_[p]] ℤ_[p])
  (d : metroCohomology p (localSplitting S p k ι s) (χ.comp (localGalHom S k ι)))
  (c : metroCohomology p s χ)

set_option maxHeartbeats 400000 in
/-- **`μ` is a pairing measure** (draft §5, splitglobal.tex l.414–426): `pairMeasure` satisfies
`IsPairingMeasure` for `ιv = localGalHom S k ι`, the hypothesis of Lemma 5.4 (`splitfactor`). -/
theorem isPairingMeasure_pairMeasure :
    IsPairingMeasure (localGalHom S k ι) (continuous_localGalHom S k ι) p s χ tr d c
      (pairMeasure S p k ι s χ tr d c) := fun U x ↦ by
  rw [coeff_proj_pairMeasure]
  exact congrArg tr (TopPairing.coeffMap_cup_of_comp (measurePairing S p k ι s χ U)
    (dotLevel (localGalHom S k ι) (continuous_localGalHom S k ι) p s χ U x)
    (measureEval S p k ι χ U x) (fun φ ψ ↦ measureBil_eq_dotLevel S p k ι s χ U φ ψ x) 2 2
    (regSpecLocal S p k ι s χ U d) (regSpecGlobal S p k ι s χ U c))

end SectionConjecture

end
