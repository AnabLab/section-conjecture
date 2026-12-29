import Mathlib.RingTheory.MvPowerSeries.Substitution
import SectionConjecture.LogBound.JointPlan.Centres.Effects
import SectionConjecture.LogBound.JointPlan.Centres.ArcTruncation

/-!
# Formal logarithms on the two charts

Trperiod 950–969 (`eq:graphlog`) and trrank 9–38. Use the actual endpoint and Lie slots
of the chart and the same scales on both sides. On the arc the logarithm is taken in
the torsion splitting. On the common side it can have any constant.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

open Equations.Jet

/-- The formal identity on the arc gives the graph identities at every jet order.
The two locations keep the supplied logarithms, inverse periods, and scales
(trperiod 950–969 and trrank 9–38). -/
theorem exists_formal_locations :
  ∀ {h d R : ℕ} {S : MarkedWires.Shape} {H : Ranks.Hodge h d R}
    (A : HodgeData S H) (θ : ℂ) (_ : θ ≠ 0)
    (c : A.jets.pointVariables.α → ℂ)
    (log : Bool → Fin h → MvPowerSeries (Fin h) ℂ)
    (inv : Bool → Matrix (Fin h) (Fin h) ℂ)
    (scale : S.inputs.α → ℂ) (_ : ∀ j, scale j ≠ 0)
    (_ : ∀ j, c (A.jets.torusAndLie (.inr j)) = 1)
    (_ : ∀ j, MvPowerSeries.subst
        (fun k => A.jets.displacement (A.jets.torusAndLie (.inl k))) (log true j) =
      A.jets.displacement (A.jets.torusAndLie (.inr j))),
    ∃ p : ∀ b : Bool, Location A b,
      (p false).inputScale = (p true).inputScale ∧
      ∀ b, (p b).theta = θ ∧ (p b).arcPoint = c ∧
        (p b).inversePeriods = inv b ∧ (p b).inputScale = scale ∧
        ∀ i j, (p b).log i j =
          Ambient.proj ℂ (Fin h) (i.val + 1) ((log b j).truncTotal (i.val + 1)) := by
  intro h d R S H A θ hθ c log inv scale hscale hc hpath
  let logs (b : Bool) (i : Fin R) (j : Fin h) :=
    Ambient.proj ℂ (Fin h) (i.val + 1) ((log b j).truncTotal (i.val + 1))
  let τ (k : Fin h) := A.jets.displacement (A.jets.torusAndLie (.inl k))
  have hτ (k : Fin h) : PowerSeries.constantCoeff (τ k) = 0 :=
    A.jets.displacement_zero _
  have hgraph (i : Fin R) (j : Fin h) :
      let L := RelativeLog.ofCoordinates A.jets.torusAndLie c (logs true i) (inv true)
      (A.jets.arc i).project (L.endpoint (L.log j)) = (A.jets.arc i).project (L.lie j) := by
    let L := RelativeLog.ofCoordinates A.jets.torusAndLie c (logs true i) (inv true)
    let ψ := (A.jets.arc i).project
    have hdelta (k : A.jets.pointVariables.α) :
        ψ (Ambient.delta ℂ A.jets.pointVariables.α (i.val + 1) k) =
          TimeJet.project i.val (A.jets.displacement k) := by
      change TimeJet.project i.val (MvPolynomial.aeval A.jets.displacement (MvPolynomial.X k)) = _
      rw [MvPolynomial.aeval_X]
    have heval : (ψ.comp L.endpoint).comp (Ambient.proj ℂ (Fin h) (i.val + 1)) =
        (TimeJet.project i.val).comp (MvPolynomial.aeval τ) := by
      apply MvPolynomial.algHom_ext
      intro k
      change ψ (MvPolynomial.aeval
        (fun l : Fin h => Ambient.delta ℂ A.jets.pointVariables.α (i.val + 1)
          (A.jets.torusAndLie (.inl l))) (MvPolynomial.X k)) =
        TimeJet.project i.val (MvPolynomial.aeval τ (MvPolynomial.X k))
      simp only [MvPolynomial.aeval_X]
      exact hdelta _
    have hlie : ψ (L.lie j) = TimeJet.project i.val
        (A.jets.displacement (A.jets.torusAndLie (.inr j))) := by
      change ψ (Ambient.coord (i.val + 1) c (A.jets.torusAndLie (.inr j)) - 1) = _
      rw [Ambient.coord, hc, map_one, add_sub_cancel_right]
      exact hdelta _
    change ψ (L.endpoint (logs true i j)) = ψ (L.lie j)
    calc
      _ = TimeJet.project i.val (MvPolynomial.aeval τ ((log true j).truncTotal (i.val + 1))) :=
        AlgHom.congr_fun heval _
      _ = TimeJet.project i.val (MvPowerSeries.subst τ (log true j)) :=
        project_aeval_truncTotal i.val τ hτ (log true j)
      _ = _ := (congrArg (TimeJet.project i.val) (hpath j)).trans hlie.symm
  let p (b : Bool) : Location A b :=
    { theta := θ
      theta_ne := hθ
      arcPoint := c
      log := logs b
      inversePeriods := inv b
      inputScale := scale
      inputScale_ne := hscale
      graphlog := by
        rintro rfl i j
        exact hgraph i j }
  exact ⟨p, rfl, fun b => ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩

end SectionConjecture.LogBound.JointPlan.Centres
