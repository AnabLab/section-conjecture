import SectionConjecture.Masser.S4.Uniformization
import Oka.Analytic.ParametricCircleIntegral

/-!
# S4. Theta functions are `C¹`

An entire function on `ℂ^g` is analytic (`oka`, Cauchy's formula on polydiscs), hence `C¹`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

namespace SectionConjecture.Masser

noncomputable section

namespace Uniformization

variable {σ : Type} [Fintype σ] {E : ProjGroup σ} (U : Uniformization E)

theorem analyticAt_theta (i : σ) (z : Fin U.g → ℂ) : AnalyticAt ℂ (fun z => U.θ z i) z :=
  analyticAt_of_differentiableOn isOpen_univ (U.entire i).differentiableOn (Set.mem_univ z)

theorem contDiff_theta (i : σ) : ContDiff ℂ 1 fun z => U.θ z i :=
  contDiff_iff_contDiffAt.mpr fun z => (U.analyticAt_theta i z).contDiffAt

end Uniformization

end

end SectionConjecture.Masser
