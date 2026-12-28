import SectionConjecture.LogBound.AbelianPanel.Moderate

/-!
# Growth after subtracting the logarithm at a fixed origin

The true logarithm supplies the bound on every patch. The rational
period subtracted in the Betti marking contributes only a constant to
each entry, uniformly on the whole marked space.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open AGp Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} (E : G.VecExt)
    (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (L : C(H.Mark, E.total.Lie (base H)))

def subtractOrigin (L₀ : E.total.Lie (base H)) : C(H.Mark, E.total.Lie (base H)) :=
  L - ContinuousMap.const H.Mark L₀

@[simp] theorem subtractOrigin_apply (L₀ : E.total.Lie (base H)) (v : H.Mark) :
    subtractOrigin E L L₀ v = L v - L₀ := rfl

theorem shifted_moderate (hg : G.AbVar)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (L₀ : E.total.Lie (base H)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℂ (E.total.Lie (base H))) (Ω : GL ι ℂ)
    (P : H.Mark → GL (Unit ⊕ ι) ℂ)
    (hP : ∀ v, (P v).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => b.repr (subtractOrigin E L L₀ v) j) 0 Ω.val) :
    Moderate (H := H) P := by
  intro X _ _ _ y hy sa g budget
  refine pair_of_row _ _ Ω (fun t => hP (y t)) (fun _ j => ?_)
  have h := log_bound E Z hg L hL hy sa g budget (b.coord j)
  refine (h.add (Growth.const (-(b.coord j L₀)))).congr fun t => ?_
  change _ = b.coord j (L (y t) - L₀)
  rw [map_sub, sub_eq_add_neg]

theorem torsion_lattice {n : ℕ} (hn : 0 < n) {v : E.total.Lie (base H)}
    (hv : n • E.total.exp (base H) v = 0) : v ∈ E.total.latticeQ (base H) := by
  refine AGp.mem_latticeQ.mpr ⟨n, hn, ?_⟩
  rw [AGp.mem_lattice, map_nsmul, hv]

end SectionConjecture.LogBound.AbelianPanel
