import SectionConjecture.LogBound.MovingGates.Substituted

/-!
# Complex slopes of a substituted gate over its coefficient field

Trmark 265–282 and trmean 217–250. The adelic budget can be chosen before
the outer observation. At each complex embedding the local slope is at most
the slope of the substituted chart at that embedding, even when the gate
is stored over a smaller number field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open PuiseuxBounds VolumeComparison Puiseux Arith MarkedCharts

variable {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J']
  {s : Subst J J' qbar} {S : Bottom} {M : MarkedChart S} {L : Type}
  [Fintype L] [DecidableEq L] {n : ℕ}
  {γ : Fin (n + 1) → (M.F.A →+* Puiseux J qbar)}
  {e : J → ℕ+} {e' : J' → ℕ+} {j₀ : J} {w : Ink J} {w' : Ink J'}
  {K : Type} [Field K] [NumberField K]

/-- One budget stores both directions of the gate. Its complex slopes are
bounded pointwise, with no maximum over conjugates. -/
theorem stored_subst_depth (hγ : Lights w e j₀ γ) (hs : s.Fits e e' j₀ w w')
    (ρ : M.G → Equiv.Perm L) (shear : Fin (n + 1) → Equiv.Perm L)
    {m D C₁ : ℕ} (hm : m = C₁ * D) (φ : K →+* qbar)
    (hφ : ∀ i y j, (γ i y).coeff j ∈ Set.range φ)
    (hU : ∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ Set.range φ) :
    ∃ price : GrowthBudget K e',
      FullRows.Stored φ price (gate HahnSeries.C ρ D m shear fun i =>
        substMarking s (γ i) ((hγ i).2.rooted s hs.kept)) ∧
      ∀ (τ : qbar →+* ℂ) j, price.h none (τ.comp φ) j ≤ w'.s (Emb.ofCompleted none τ) := by
  subst m
  obtain ⟨f, hf⟩ := stored_gate_subst_allLabels hγ hs C₁
  obtain ⟨b, nn, sm, top⟩ := f.2.envelope
  refine ⟨_, hf ρ shear D φ hφ hU b nn sm top, fun τ _ => ?_⟩
  have he : Emb.ofCompleted none (τ.comp φ) = (Emb.ofCompleted none τ).comap φ := by
    refine Eq.trans (congrArg (Emb.ofCompleted none) ?_)
      (Emb.ofCompleted_cHom ((Emb.ofCompleted none τ).comap φ))
    exact congrArg (fun χ : qbar →+* completedAt none => χ.comp φ)
      (Emb.cHom_ofCompleted none τ).symm
  change w'.s.press φ (Emb.ofCompleted none (τ.comp φ)) ≤ _
  rw [he]
  exact w'.s.press_le φ _

end SectionConjecture.LogBound.MovingGates
