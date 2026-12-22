import SectionConjecture.AbelianVarieties.MordellWeil
import SectionConjecture.Foundations.AbVarBridge
import Mathlib.NumberTheory.Padics.Complex

/-!
# The logarithmic defect `δ_p(B/K)` (draft §5, splitglobal.tex l.58–64)

The draft defines, for an abelian variety `B` over a number field `K`,
`δ_p(B/K) = [K:ℚ] dim B - dim_{ℚ_p} im(B(K) ⊗ ℚ_p → ∏_{v | p} Lie B(K_v))`.

We index the places by embeddings `σ : K → ℂ_p` and use the logarithm of
`B(ℂ_p)` along each `σ`, in the chart coordinates of oai-miner's `AV.OriginChart.logSpace`.
This gives the same image dimension. The `K_v`-linear map
`Lie B(K_v) → ∏_{σ | v} Lie B ⊗_{K,σ} ℂ_p` is injective, so the two images are isomorphic
over `ℚ_p`.

The defect depends a priori on a chart `O` at the origin and a choice of local logarithms `u`.
Logarithms are unique (`Logarithm.unique`), and their existence is `exists_hasLog`
(oai-miner). Independence of the chart, nonnegativity, isogeny invariance and additivity are
recorded below as open statements.
-/

noncomputable section

namespace SectionConjecture

open AV

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime]

/-- `ℂ_p` viewed as a `K`-algebra through the embedding `σ`. -/
def EmbCp (_σ : K →+* ℂ_[p]) : Type := ℂ_[p]

namespace EmbCp

variable {p} (σ : K →+* ℂ_[p])

instance : Field (EmbCp p σ) := inferInstanceAs (Field ℂ_[p])
instance : TopologicalSpace (EmbCp p σ) := inferInstanceAs (TopologicalSpace ℂ_[p])
instance : T2Space (EmbCp p σ) := inferInstanceAs (T2Space ℂ_[p])
instance : Algebra K (EmbCp p σ) := σ.toAlgebra
instance : Algebra ℚ_[p] (EmbCp p σ) := inferInstanceAs (Algebra ℚ_[p] ℂ_[p])

end EmbCp

/-- The dimension of an abelian variety as a natural number. -/
def _root_.SAV.AbVar.dimNat (A : SAV.AbVar K) : ℕ := (WithBot.unbotD 0 A.dim).toNat

/-- The simultaneous log image `ℒ_p(B/K)` over all embeddings `K → ℂ_p`. -/
abbrev defectLogSpace (A : SAV.AbVar K) (O : OriginChart A)
    (u : ∀ σ : K →+* ℂ_[p], O.Logarithm (EmbCp p σ)) :=
  OriginChart.logSpace u p

/-- **The logarithmic defect** `δ_p(B/K) = [K:ℚ] dim B - dim_{ℚ_p} ℒ_p(B/K)`, as an integer. -/
def defect [NumberField K] (A : SAV.AbVar K) (O : OriginChart A)
    (u : ∀ σ : K →+* ℂ_[p], O.Logarithm (EmbCp p σ)) : ℤ :=
  (Module.finrank ℚ K * A.dimNat : ℕ) - Module.finrank ℚ_[p] (defectLogSpace p A O u)

/-- The log image is finite dimensional when `B(K)` is finitely generated. Mordell–Weil
(`SAV.mordellWeil` in openai/math) provides this over number fields. -/
theorem finiteDimensional_defectLogSpace (A : SAV.AbVar K) (O : OriginChart A)
    (u : ∀ σ : K →+* ℂ_[p], O.Logarithm (EmbCp p σ)) [Module.Finite ℤ (A.Point K)] :
    FiniteDimensional ℚ_[p] (defectLogSpace p A O u) := by
  unfold defectLogSpace OriginChart.logSpace
  infer_instance

end SectionConjecture

end
