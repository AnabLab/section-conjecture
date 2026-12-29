import SectionConjecture.LogBound.FullRows.Uniform
import SectionConjecture.LogBound.MovingGates.StoredDepth

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith Filter
open CompositeHeights (Fare)
open MarkedCharts MovingGates TateSeeds

variable {S : Bottom}

/-- One envelope for a finite family of seed gates, chosen before the labels and
the coefficient field. The same budget controls the complex slope at each embedding
and the offset at the infinite place. -/
theorem stored_seed_uniform_depth [DecidableEq S.A] (U : Coords S) (r : Route S Unit) :
    ∃ (K : ℝ) (T : Finset S.A), 1 ≤ K ∧ ∀ M : MarkedChart S, r.Fit M →
      ∃ w : Ink Unit,
        (∀ v, w.s v = K * (start T M.q v + ∑ i, chord S.C (r.centre i) M.q v +
          fee v ((Nat.card M.G : qbar)⁻¹) + wild v.base M.e + CompositeHeights.arcSlope r.arc v)) ∧
        (∀ v j, w.h v j = w.s v) ∧
        ∀ {ι : Type} [Finite ι] (γ : ι → r.Markings M U) (C₁ : ℕ),
          ∃ (hγ : ∀ t i y, (γ t i).1 y ∈ (fibre U).Rooted) (f : Fare),
          ∃ (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b),
            (∀ v : Emb qbar, f.2 v ≤ b v.base) ∧
            ∀ {L : Type} [Fintype L] [DecidableEq L] (ρ : M.G → Equiv.Perm L)
              (shear : ι → Fin (r.n + 1) → Equiv.Perm L) (D : ℕ) {K' : Type} [Field K']
              [NumberField K'] (φ : K' →+* qbar),
              (∀ t i y j, ((γ t i).1 y).coeff j ∈ Set.range φ) →
              ∀ t,
                Stored φ
                  (paid (mint w φ b nn sm) (fun _ => M.e) () (2 * (30 * r.n * ((C₁ + 1) * D)) + f.1))
                  (seedGate ρ D (C₁ * D) (r.withShear (shear t)) (γ t) (hγ t)) ∧
                (∀ (τ : qbar →+* ℂ) j,
                  (paid (mint w φ b nn sm) (fun _ => M.e)
                    () (2 * (30 * r.n * ((C₁ + 1) * D)) + f.1)).h none (τ.comp φ) j ≤
                    w.s (Emb.ofCompleted none τ)) ∧
                ∀ τ : qbar →+* ℂ, (mint w φ b nn sm).b none (τ.comp φ) ≤ b none := by
  obtain ⟨K, T, hK, H⟩ := stored_seed_uniform U r
  refine ⟨K, T, hK, fun M fit => ?_⟩
  obtain ⟨w, hs, hh, hst⟩ := H M fit
  refine ⟨w, hs, hh, fun {ι} _ γ C₁ => ?_⟩
  obtain ⟨hγ, f, hf⟩ := hst γ C₁
  -- Fix the envelope of the fare before the labels, the field and the embeddings.
  obtain ⟨b, nn, sm, top⟩ := f.2.envelope
  refine ⟨hγ, f, b, nn, sm, top, fun {L} _ _ ρ shear D K' _ _ φ hφ t =>
    ⟨hf ρ shear D φ hφ b nn sm top t, fun τ _ => ?_, fun _ => le_rfl⟩⟩
  -- The complex slope at `τ.comp φ` is the main slope pressed down to `K'`.
  have he : Emb.ofCompleted none (τ.comp φ) = (Emb.ofCompleted none τ).comap φ := by
    refine Eq.trans (congrArg (Emb.ofCompleted none) ?_)
      (Emb.ofCompleted_cHom ((Emb.ofCompleted none τ).comap φ))
    exact congrArg (fun χ : qbar →+* completedAt none => χ.comp φ)
      (Emb.cHom_ofCompleted none τ).symm
  change w.s.press φ (Emb.ofCompleted none (τ.comp φ)) ≤ _
  rw [he]
  exact w.s.press_le φ _

end
end SectionConjecture.LogBound.FullRows
