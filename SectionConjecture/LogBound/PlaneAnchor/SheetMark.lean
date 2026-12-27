import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homotopy.Lifting

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open scoped unitInterval

/-- Extend one prescribed mark over the logarithmic domain of a single chart.
The same choice varies continuously along every full turn and along the
straight interpolation in the two base coordinates and logarithmic time. -/
theorem sheet_mark {S G : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V : Set (S × G × ℂ)} {W : Set ((S × G × ℂ) × ℂ)}
    [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    (hW : ∀ y z, (y, z) ∈ W ↔ y ∈ V ∧ Puiseux.q z = y.2.2)
    (turn : ∀ y z, (y, z) ∈ W → ∀ r : ℝ,
      ((y.1, y.2.1, y.2.2 * Puiseux.q r), z + (r : ℂ)) ∈ W)
    (join : ∀ y z y' z', (y, z) ∈ W → (y', z') ∈ W →
      ∃ γ : Path y y', ∀ t : I, (γ t, Path.segment z z' t) ∈ W ∧
        (γ t).1 = Path.segment y.1 y'.1 t ∧
        (γ t).2.1 = Path.segment y.2.1 y'.2.1 t)
    (H : Hall) (ℓ : C(↥W, H.Pt)) (w₀ : ↥W) (s₀ : H.Mark) (h₀ : H.loc s₀ = ℓ w₀) :
    ∃ s : S × G × ℂ → ℂ → H.Mark,
      s w₀.val.1 w₀.val.2 = s₀ ∧
      (∀ w : ↥W, H.loc (s w.val.1 w.val.2) = ℓ w) ∧
      Continuous (fun w : ↥W => s w.val.1 w.val.2) ∧
      (∀ y ∈ V, ∀ z, Puiseux.q z = y.2.2 →
        Continuous (fun t : I =>
          s (y.1, y.2.1, y.2.2 * Puiseux.q (t : ℂ)) (z + (t : ℂ)))) ∧
      ∀ w : ↥W, ∃ γ : Path w₀ w, ∃ δ : Path s₀ (s w.val.1 w.val.2), ∀ t : I,
        (γ t).val.1.1 = Path.segment w₀.val.1.1 w.val.1.1 t ∧
        (γ t).val.1.2.1 = Path.segment w₀.val.1.2.1 w.val.1.2.1 t ∧
        (γ t).val.2 = Path.segment w₀.val.2 w.val.2 t ∧
        δ t = s (γ t).val.1 (γ t).val.2 ∧ H.loc (δ t) = ℓ (γ t) := by
  classical
  obtain ⟨F, ⟨hF₀, hF⟩, -⟩ := H.covering.existsUnique_continuousMap_lifts ℓ w₀ s₀ h₀
  let s : S × G × ℂ → ℂ → H.Mark := fun y z => if h : (y, z) ∈ W then F ⟨(y, z), h⟩ else s₀
  have hs (w : ↥W) : s w.val.1 w.val.2 = F w := dite_eq_left w.2
  have hloc (w : ↥W) : H.loc (F w) = ℓ w := congrFun hF w
  refine ⟨s, (hs w₀).trans hF₀, fun w => (congrArg H.loc (hs w)).trans (hloc w),
    F.continuous.congr fun w => (hs w).symm, fun y hy z hz => ?_, fun w => ?_⟩
  · have hyz : (y, z) ∈ W := (hW y z).2 ⟨hy, hz⟩
    let c : I → ↥W := fun t =>
      ⟨((y.1, y.2.1, y.2.2 * Puiseux.q (t : ℂ)), z + (t : ℂ)), turn y z hyz t⟩
    have hc : Continuous c := by fun_prop
    exact (F.continuous.comp hc).congr fun t => (hs (c t)).symm
  · obtain ⟨γ', hγ'⟩ := join w₀.val.1 w₀.val.2 w.val.1 w.val.2 w₀.2 w.2
    let γ : Path w₀ w :=
      { toFun := fun t => ⟨(γ' t, Path.segment w₀.val.2 w.val.2 t), (hγ' t).1⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (Prod.ext γ'.source (Path.source _))
        target' := Subtype.ext (Prod.ext γ'.target (Path.target _)) }
    exact ⟨γ, (γ.map F.continuous).cast hF₀.symm (hs w), fun t =>
      ⟨(hγ' t).2.1, (hγ' t).2.2, rfl, (hs (γ t)).symm, hloc (γ t)⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Transport
