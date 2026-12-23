import SectionConjecture.Masser.S7.Special
import SectionConjecture.Masser.S8.Core.Main
import SectionConjecture.Masser.S4.Box
import SectionConjecture.Masser.S1.Grid
import SectionConjecture.Masser.S2.Liouville
import SectionConjecture.Masser.S2.Siegel
import SectionConjecture.Masser.S2.PolyHeight
import SectionConjecture.Masser.S5.Products

/-!
# S8a. Masser's theorem for a simple abelian variety (Masser 1984, §4)

For a simple embedded abelian variety over `ℚ̄` and a height bound `c₀` there are
`C, κ, μ` such that: if `P` is algebraic of degree `≤ D` and the multiples `m P`,
`m ≤ C D^κ`, all have height `≤ c₀`, then `P` is torsion of order `≤ C D^λ`.

This is §4 of Masser 1984 with (12)–(13) taken as hypothesis: there the bound on
`h(s b P)` comes from `q(P) ≤ C⁻¹ D^(-κ)` and Lemma 7; here it is supplied by S8c from
`2q = h + h∘[-1] + O(1)` (S3e), so S8a needs no Néron–Tate theory.
Steps (internal files of the stage):
1. Parameters (Masser (4)–(11)): `t`, `ε`, `L`, `S₀`, `S`, `B` as powers of `D`.
2. Stewart's trick: `v = b u - ω` small (S4b).
3. Lemma 11: a linear form `θ₀' = ∑ kᵢ θᵢ` with small integer `kᵢ` nonvanishing at
   `s v` (Gelfond S2c).
4. Lemma 12: auxiliary polynomial `P₀` in `t(g+1)` variables, integer coefficients
   `≤ D^(c L)`, vanishing on `Zᵗ(S₀)` (Siegel S2b).
5. Lemmas 13–15: extrapolation to `Zᵗ(S)` by the grid Schwarz lemma (S1c), growth of `θ`
   (S4a), and Liouville (S2a).
6. Conclusion: Lemma 5 (S5a) and the special zero estimate (S7c).
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

namespace SectionConjecture.Masser

variable {σ : Type} [Fintype σ]

theorem masser_core (E : ProjGroup σ) (hE : E.IsSimple) (hQ : E.IsDefinedOverQbar)
    (hU : Nonempty (Uniformization E)) (c₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ κ μ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ P : E.G, PS.IsAlgPt (E.ι P) →
      PS.degree (E.ι P) ≤ D →
      (∀ m : ℕ, (m : ℝ) ≤ C * (D : ℝ) ^ κ → PS.height (E.ι (m • P)) ≤ c₀) →
      ∃ T : ℕ, 1 ≤ T ∧ (T : ℝ) ≤ C * (D : ℝ) ^ μ ∧ T • P = 0 :=
  S8a.masser_core E hE hQ hU c₀

end SectionConjecture.Masser
