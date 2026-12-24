import SectionConjecture.LogBound.FullRows.Interface
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.PoleCost

/-!
# Stored over a larger number field

The leaf gates are wanted over arbitrary larger number fields with uniform rates. A gate stored
over `K` through `φ' ∘ ι` is stored over every number field `K'` with `ι : K →+* K'` through `φ'`,
for the pulled-back budget `extendBudget ι s` (`Stored.extend`). The offsets and slopes of that
budget at an embedding `τ` of `K'` are those of `s` at the restriction `τ ∘ ι`. Averaging over
embeddings commutes with restriction (openai/math `Arith.Emb.expect_comp`), so the averaged
offsets and slopes at each place, and hence their sums over places, are those of `s`.

* `quote_map_up`: a cost at the restriction `τ ∘ ι` is a cost of the base-changed matrix at `τ`.
* `full_map_up`: the coefficient budget passes to the base change, for any dominating budget.
* `extendBudget`, `Stored.extend`.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux Arith

variable {J K K' X Y : Type} [Field K] [Field K'] [Fintype J] {e : J → ℕ+}

omit [Fintype J] in
theorem up_comp {L : Type} [Field L] (ι : K →+* K') (φ : K' →+* L) (f : Puiseux J K) :
    up (φ.comp ι) f = up φ (up ι f) := by
  ext i
  simp [coeff_up]

omit [Fintype J] in
theorem upU_comp {L : Type} [Field L] [Fintype X] [DecidableEq X] (ι : K →+* K') (φ : K' →+* L)
    (u : (Matrix X X (Puiseux J K))ˣ) : upU (φ.comp ι) u = upU φ (upU ι u) := by
  ext : 1
  simp only [upU_val, Matrix.map_map]
  congr 1

/-- A cost at the restriction `τ ∘ ι` is a cost of the base change at `τ`. -/
theorem quote_map_up [Fintype X] [Fintype Y] (ι : K →+* K') {v : Option Nat.Primes}
    (τ : K' →+* completedAt v) {h : J → ℝ} {m : J → ℤ} {b : ℝ} {M : Matrix X Y (Puiseux J K)}
    (H : Quote e v (τ.comp ι) h m b M) : Quote e v τ h m b (M.map (up ι)) where
  pole i hi := H.pole i fun h0 => hi (by rw [coeffM_map_up, h0, Matrix.map_zero _ (map_zero ι)])
  bulk := by
    have hc : ∀ i, fiberCost e m v τ h (M.map (up ι)) i = fiberCost e m v (τ.comp ι) h M i :=
      fun i => by simp only [fiberCost, coeffM_map_up, Matrix.map_map, RingHom.coe_comp]
    exact ⟨fun i => (hc i).trans_le (H.bulk.single i),
      fun hv s => by simpa only [hc] using H.bulk.range hv s⟩

/-- The coefficient budget passes to the base change, for any dominating budget over `K'`. -/
theorem full_map_up [NumberField K] [NumberField K'] [Fintype X] [Fintype Y] (ι : K →+* K')
    {s : GrowthBudget K e} {s' : GrowthBudget K' e} (hm : s.m ≤ s'.m)
    (hb : ∀ v τ, s.b v (τ.comp ι) ≤ s'.b v τ) (hh : ∀ v τ, s.h v (τ.comp ι) ≤ s'.h v τ)
    {M : Matrix X Y (Puiseux J K)} (H : s.Full M) : s'.Full (M.map (up ι)) := by
  have hq : ∀ v (τ : K' →+* completedAt v), Quote e v τ (s'.h v τ) s'.m (s'.b v τ)
      (M.map (up ι)) := fun v τ =>
    (quote_map_up ι τ ⟨H.pole, H.bulk v (τ.comp ι)⟩).mono (hh v τ) (s'.h_nonneg v τ) hm (hb v τ)
  exact ⟨(hq none (Classical.choice (inferInstance : Nonempty (K' →+* ℂ)))).pole,
    fun v τ => (hq v τ).bulk⟩

/-- The budget `s` over `K`, pulled back to `K'`: at an embedding `τ` of `K'`, the offsets and
slopes of `s` at `τ ∘ ι`. The averages over embeddings at each place are those of `s`. -/
def extendBudget [NumberField K] [NumberField K'] (ι : K →+* K') (s : GrowthBudget K e) :
    GrowthBudget K' e where
  m := s.m
  b v τ := s.b v (τ.comp ι)
  h v τ := s.h v (τ.comp ι)
  m_nonneg := s.m_nonneg
  b_nonneg v _ := s.b_nonneg v _
  h_nonneg v _ := s.h_nonneg v _
  b_summable := s.b_summable.congr fun v => (Arith.Emb.expect_comp ι (fun σ => s.b v σ)).symm
  h_summable j :=
    (s.h_summable j).congr fun v => (Arith.Emb.expect_comp ι (fun σ => s.h v σ j)).symm

omit [Fintype J] in
/-- The averaged offsets of the pulled-back budget are those of `s`. -/
theorem expect_extendBudget_b [NumberField K] [NumberField K'] (ι : K →+* K')
    (s : GrowthBudget K e) (v : Option Nat.Primes) :
    Finset.expect Finset.univ (fun τ : K' →+* completedAt v => (extendBudget ι s).b v τ) =
      Finset.expect Finset.univ (fun σ : K →+* completedAt v => s.b v σ) :=
  Arith.Emb.expect_comp ι (fun σ => s.b v σ)

omit [Fintype J] in
/-- The averaged slopes of the pulled-back budget are those of `s`. -/
theorem expect_extendBudget_h [NumberField K] [NumberField K'] (ι : K →+* K')
    (s : GrowthBudget K e) (v : Option Nat.Primes) (j : J) :
    Finset.expect Finset.univ (fun τ : K' →+* completedAt v => (extendBudget ι s).h v τ j) =
      Finset.expect Finset.univ (fun σ : K →+* completedAt v => s.h v σ j) :=
  Arith.Emb.expect_comp ι (fun σ => s.h v σ j)

/-- **A gate stored over `K` is stored over every larger number field**, for the pulled-back
budget (and so for every larger budget, by `Stored.up`). -/
theorem Stored.extend [NumberField K] [NumberField K'] [Fintype X] [DecidableEq X]
    (ι : K →+* K') {φ' : K' →+* qbar} {s : GrowthBudget K e} {g : Air J qbar X}
    (h : Stored (φ'.comp ι) s g) : Stored φ' (extendBudget ι s) g := by
  have hg : g = upU φ' (upU ι (downU (φ'.comp ι) g)) := by
    rw [← upU_comp, h.upU_downU]
  rw [hg]
  refine Stored.of_carries ⟨?_, ?_⟩
  · rw [upU_val]
    exact full_map_up ι le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) h.carries.1
  · rw [← map_inv, upU_val]
    exact full_map_up ι le_rfl (fun _ _ => le_rfl) (fun _ _ => le_rfl) h.carries.2

end

end SectionConjecture.LogBound.FullRows
