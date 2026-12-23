import SectionConjecture.Masser.S7.Special
import SectionConjecture.Masser.S4.Box
import SectionConjecture.Masser.S1.Grid
import SectionConjecture.Masser.S2.Liouville
import SectionConjecture.Masser.S2.Siegel
import SectionConjecture.Masser.S2.PolyHeight
import SectionConjecture.Masser.S5.Products

/-!
# S8a. Reduction of `masser_core` to large degrees

Masser's argument in §4 of *Small values of the quadratic part of the Néron–Tate height*
(Compositio Math. 53 (1984)) assumes that the degree bound `D` is large in terms of the
abelian variety and of the height bound `c₀`. The statement `Masser.masser_core` is for
every `D ≥ 1`. Small `D` are reduced to a fixed `D₀`: with the constant `C D₀^(κ + μ)`,
the hypothesis at `D` gives the hypothesis at `max D D₀`, and the conclusion there gives
the conclusion at `D`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

namespace SectionConjecture.Masser

variable {σ : Type} [Fintype σ]

/-- The statement of `masser_core` for a constant `C` and exponents `κ, μ`, restricted to
the degrees `D ≥ D₀`. -/
def MasserCoreFrom (E : ProjGroup σ) (c₀ C : ℝ) (κ μ D₀ : ℕ) : Prop :=
  ∀ D : ℕ, D₀ ≤ D → 1 ≤ D → ∀ P : E.G, PS.IsAlgPt (E.ι P) → PS.degree (E.ι P) ≤ D →
    (∀ m : ℕ, (m : ℝ) ≤ C * (D : ℝ) ^ κ → PS.height (E.ι (m • P)) ≤ c₀) →
    ∃ T : ℕ, 1 ≤ T ∧ (T : ℝ) ≤ C * (D : ℝ) ^ μ ∧ T • P = 0

private lemma pow_max_le {C E D : ℝ} (hC : 0 ≤ C) (hE : 1 ≤ E) (hD : 1 ≤ D) {k n : ℕ}
    (hk : k ≤ n) : C * max D E ^ k ≤ C * E ^ n * D ^ k := by
  have h1 : max D E ≤ D * E :=
    max_le (le_mul_of_one_le_right (by linarith) hE) (le_mul_of_one_le_left (by linarith) hD)
  have h2 : max D E ^ k ≤ (D * E) ^ k :=
    pow_le_pow_left₀ (le_trans (by linarith) (le_max_left D E)) h1 k
  have h3 : E ^ k ≤ E ^ n := pow_le_pow_right₀ hE hk
  calc C * max D E ^ k ≤ C * (D ^ k * E ^ k) := by
        rw [← mul_pow]; exact mul_le_mul_of_nonneg_left h2 hC
    _ ≤ C * (D ^ k * E ^ n) := by
        gcongr
    _ = C * E ^ n * D ^ k := by ring

/-- If `masser_core` holds for all large `D`, it holds for all `D ≥ 1`. -/
theorem masser_core_of_eventually (E : ProjGroup σ) (c₀ : ℝ)
    (h : ∃ C : ℝ, 0 < C ∧ ∃ κ μ D₀ : ℕ, MasserCoreFrom E c₀ C κ μ D₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ κ μ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ P : E.G, PS.IsAlgPt (E.ι P) →
      PS.degree (E.ι P) ≤ D →
      (∀ m : ℕ, (m : ℝ) ≤ C * (D : ℝ) ^ κ → PS.height (E.ι (m • P)) ≤ c₀) →
      ∃ T : ℕ, 1 ≤ T ∧ (T : ℝ) ≤ C * (D : ℝ) ^ μ ∧ T • P = 0 := by
  obtain ⟨C, hC, κ, μ, D₀, hD₀⟩ := h
  have hE₀ : (1 : ℝ) ≤ (max D₀ 1 : ℕ) := by exact_mod_cast le_max_right D₀ 1
  refine ⟨C * ((max D₀ 1 : ℕ) : ℝ) ^ (κ + μ), by positivity, κ, μ, ?_⟩
  intro D hD P hP hdeg hht
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hcast : ((max D (max D₀ 1) : ℕ) : ℝ) = max (D : ℝ) ((max D₀ 1 : ℕ) : ℝ) :=
    Nat.cast_max _ _
  obtain ⟨T, hT1, hTle, hT⟩ := hD₀ (max D (max D₀ 1))
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_left hD) P hP
    (hdeg.trans (le_max_left _ _)) fun m hm => hht m <| by
      rw [hcast] at hm
      exact hm.trans (pow_max_le hC.le hE₀ hD1 (Nat.le_add_right κ μ))
  refine ⟨T, hT1, ?_, hT⟩
  rw [hcast] at hTle
  exact hTle.trans (pow_max_le hC.le hE₀ hD1 (Nat.le_add_left μ κ))

end SectionConjecture.Masser
