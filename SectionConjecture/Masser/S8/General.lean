import SectionConjecture.Masser.S8.Core
import SectionConjecture.Masser.S8.Poincare
import SectionConjecture.Masser.S8.General.Embedded

/-!
# S8c. Masser's theorem for an embedded abelian variety (Masser 1984, §5)

Let `q` be a function on the algebraic points with `q(m P) = m² q(P)` and
`h(P) ≤ 2 q(P) + C₁` (from S3e: `2q = h + h∘[-1] + O(1)` and `h ≥ 0`). Then
`q(P) ≥ c D^(-κ)` for nontorsion algebraic `P` of degree `≤ D`.

Proof: if `q(P) ≤ c D^(-κ)` then `h(m P) ≤ 2 m² q(P) + C₁ ≤ c₀` for `m ≤ C D^(κ/2)`;
push to the simple factors with `exists_height_map_le` (S8b), apply `masser_core`
(its uniformization from `exists_uniformization E hM`, inherited by the factors)
(S8a) to each, and use finiteness of the joint kernel.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

namespace SectionConjecture.Masser

variable {σ : Type} [Fintype σ]

theorem masser_embedded (E : ProjGroup σ) (hE : E.IsAbelian) (hQ : E.IsDefinedOverQbar)
    (hM : E.HasModel)
    (q : E.G → ℝ) (C₁ : ℝ)
    (hq : ∀ (m : ℕ) (P : E.G), PS.IsAlgPt (E.ι P) → q (m • P) = (m : ℝ) ^ 2 * q P)
    (hh : ∀ P : E.G, PS.IsAlgPt (E.ι P) → PS.height (E.ι P) ≤ 2 * q P + C₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ κ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ P : E.G, PS.IsAlgPt (E.ι P) →
      PS.degree (E.ι P) ≤ D → ¬IsOfFinAddOrder P → c / (D : ℝ) ^ κ ≤ q P :=
  S8c.masser_embedded E hE hQ hM q C₁ hq hh

end SectionConjecture.Masser
