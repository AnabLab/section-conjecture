import SectionConjecture.Masser.S4.GEq.Upper
import SectionConjecture.Masser.S4.GEq.Lower
import SectionConjecture.Masser.S4.GEq.Analytic

/-!
# S4. The dimension of a uniformized abelian variety

For a theta uniformization `U` of `E`, `U.g = dim E`: `dim E ≤ g` by the Schwarz lemma
(`dim_le_g`) and `g ≤ dim E` since the periods are discrete (`g_le_dim`).
`Uniformization.g_eq` is proved here, after its halves.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

namespace SectionConjecture.Masser

variable {σ : Type} [Fintype σ]

theorem Uniformization.g_le_dim {E : ProjGroup σ} (U : Uniformization E) :
    U.g ≤ PS.dim (Set.range E.ι) :=
  U.g_le_dim_of_contDiff U.contDiff_theta

/-- The dimension of a uniformization is the dimension of `E`. -/
theorem Uniformization.g_eq {E : ProjGroup σ} (U : Uniformization E) :
    U.g = PS.dim (Set.range E.ι) :=
  le_antisymm U.g_le_dim U.dim_le_g

end SectionConjecture.Masser
