import SectionConjecture.LogBound.AbelianPanel.HalfDrape
import SectionConjecture.LogBound.AbelianPanel.ShiftedLogarithm
import SectionConjecture.LogBound.AbelianPanel.ShiftedGrowth

/-!
# Rebase an existing standard panel without choosing a new Lie basis

The map from the translated frame is the identity on de Rham classes.
Strictness therefore preserves the de Rham flag, including its support.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open AGp Cell Module Matrix Groups

namespace SectionConjecture.LogBound.AbelianPanel

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem same_drape {X Y : Panel 2 H ι} (u : X.Map Y) (hd : u.dR = 1)
    (v : H.Mark) (k : ℤ) : X.drape v k = Y.drape v k := by
  have eq := u.strict v k
  rw [hd, Matrix.map_one _ (map_zero _) (map_one _)] at eq
  simpa only [Matrix.mulVecLin_one, Submodule.map_id, LinearMap.range_id, top_inf_eq] using eq

variable {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {L : C(H.Mark, E.total.Lie (base H))}

set_option maxHeartbeats 400000 in
/-- Reuse the original unshifted frame at another rational origin.
In particular the new panel has the original absolute period matrix. -/
theorem Standard.rebase (B : Standard E Z a L) (hg : G.AbVar)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (L₀ : E.total.Lie (base H)) (h₀ : L₀ ∈ E.total.latticeQ (base H)) :
    ∃ (A : Standard E Z a (subtractOrigin E L L₀)) (u : A.F.P.Map B.F.P),
      A.b = B.b ∧ A.d = B.d ∧ A.Ω = B.Ω ∧ A.support = B.support ∧
      A.F.c = B.F.c ∧ u.dR = 1 ∧ u.β = bettiTranslation (bettiOffset E hg a L₀ h₀) := by
  have hr (Ω : GL ι ℂ) (ho : FitsPeriod (base H) a B.d Ω) (v : H.Mark) :
      (B.F.P.P v).val = Matrix.fromBlocks 1
        (Matrix.of fun _ j => extendDual (base H) (B.b.coord j) (L v)) 0 Ω.val := by
    refine (B.F.period_matrix ho v).trans ?_
    congr 1
    ext i j
    simp only [Matrix.of_apply, B.row, Matrix.fromBlocks_apply₁₂,
      extend_coord, Basis.coord_apply]
  obtain ⟨T, u, hc, hd, hb, hrow⟩ :=
    B.F.shifted_logarithm E Z hg B.b.coord B.match_d L hr L₀ h₀
  have row (v : H.Mark) : (T.P.P v).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => (extendBasis (base H) B.b).repr (subtractOrigin E L L₀ v) j)
      0 B.Ω.val := by
    simpa only [subtractOrigin_apply, extend_coord, Basis.coord_apply] using hrow B.Ω B.absolute v
  have reg : Coefficients.Moderate (H := H) T.P.P :=
    shifted_moderate E Z L hg hL L₀ (extendBasis (base H) B.b) B.Ω T.P.P row
  obtain ⟨_, hn, hs⟩ := T.exists_steps hg
  have weight (v : H.Mark) (k : ℤ) : (T.P.fiber v).W k = std (-relativeWeight) (-k) := by
    rw [← B.weight v k]
    exact Submodule.ext fun x => ((hs v).weight k x).trans ((B.F.steps hg hn v).weight k x).symm
  have filt (v : H.Mark) :
      (T.P.fiber v).F = push (T.P.P v).val (std (relativeGrade B.support)) := by
    funext k
    have eq := (same_drape u hd v k).trans (B.drape v k)
    rw [Panel.drape, glSub_inv, OrderIso.symm_apply_eq, glSub_eq_map] at eq
    exact eq
  have floor (v : H.Mark) : (T.P.fiber v).F 0 = ⊤ := (hs v).full 0 le_rfl
  let A : Standard E Z a (subtractOrigin E L L₀) :=
    ⟨B.b, B.d, B.match_d, T, B.Ω, B.absolute, row, reg, B.support, weight, filt, floor⟩
  exact ⟨A, u, rfl, rfl, rfl, rfl, hc, hd, hb⟩

end SectionConjecture.LogBound.AbelianPanel
