import SectionConjecture.LogBound.AbelianPanel.Action
import SectionConjecture.LogBound.AbelianPanel.Row

/-!
# The normalized period matrix from path evaluations
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel.Framed

variable {H : Hall} {G : AGp (Sp H.E)} {Y : G.pt (Sp.pt (algebraMap H.E H.A))}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)} {d : Basis ι H.E ((single G.alg).HN 1)}
    (F : Framed Y a d)

/-- A system of pointwise path readings suffices to normalize the entire matrix.
Only the values on de Rham columns must vary continuously. -/
theorem normalized (h : G.AbVar) (L : C(H.Mark, ι → ℂ))
    (q : ∀ v, (relative Y).HB (H.seat (H.loc v)) ℚ 1 →ₗ[ℚ] ℚ)
    (qC : ∀ v, (relative Y).HB (H.seat (H.loc v)) ℂ 1 →ₗ[ℂ] ℂ)
    (hδ : ∀ v, q v (boundaryB (sectionOf G 0) (sectionOf G Y) (H.seat (H.loc v))
      (unitB (H.seat (H.loc v)) ℚ 1)) = 1)
    (hc : ∀ v x, qC v ((relative Y).coeffB (H.seat (H.loc v)) 1 (algebraMap ℚ ℂ) x) =
      (q v x : ℂ))
    (ha : ∀ v j, qC v ((relative Y).periodN (H.eval v) 1 (F.c (.inr j))) = L v j) :
    ∃ F' : Framed Y a d, F'.c = F.c ∧
      ∀ Ω : GL ι ℂ, FitsPeriod (base H) a d Ω → ∀ v,
        (F'.P.P v).val = Matrix.fromBlocks 1 (Matrix.of fun _ j => L v j) 0 Ω.val := by
  obtain ⟨F', he, hz⟩ := F.corrected h (q H.zero) (hδ H.zero)
  have first (v : H.Mark) : q v (F'.m.b v (.inl ())) = 1 := by rw [F'.first_at h, hδ]
  have act (v : H.Mark) (j : ι) :
      ∑ i, (F'.P.P v).val i (.inr j) * (q v (F'.m.b v i) : ℂ) = L v j := by
    rw [F'.period_action v _ _ (hc v), he, ha]
  have hr := F'.relative_row h L (fun v => ⟨q v, first v, act v⟩)
    (q H.zero) (first H.zero) hz (act H.zero)
  refine ⟨F', he, fun Ω hΩ v => (F'.period_matrix hΩ v).trans ?_⟩
  simp only [hr]

end SectionConjecture.LogBound.AbelianPanel.Framed
