import SectionConjecture.LogBound.Volume.Thresholds

/-!
# One mesh for every later accuracy

trchoice.tex l.352–367 and l.379–405, trmean.tex l.122–133 (§23.7). The strike mesh is fixed
before sampling, from the smallest accuracy `σ₀` alone (`σ₀ = δ / 100` in Theorem 19.1). The
later accuracy `σ = σ₀ + η` is not known at that time. The same cutoff, the same finite set of
strikes and the same tail estimates then serve for every `σ ≥ σ₀`, with a larger allowance.

* `Increment.Mesh.mono`: a mesh at a tolerance is a mesh at every larger tolerance.
* `Increment.Mesh.ofStep`: the mesh `{i h | i ≤ ⌊M / h⌋}` of a prescribed step `h ≤ ε / (1 + M)`,
  with at most `⌊M / h⌋ + 1` points (`card_ofStep_le`).
* `Thresholds.widen`: thresholds at `σ₀` are thresholds at every `σ ≥ σ₀`, with the same cutoff
  and strikes (`widen_mesh`), and a larger allowance (`allowance_le_widen`).
-/

open MeasureTheory Set Filter Topology

namespace SectionConjecture.LogBound

noncomputable section

namespace Flags.Increment.Mesh

variable {ε ε' : ℝ}

/-- A mesh at a tolerance is a mesh at every larger tolerance, with the same cutoff and the
same points. -/
def mono (t : Mesh ε) (h : ε ≤ ε') : Mesh ε' where
  M := t.M
  pos := t.pos
  Q := t.Q
  gap x hx := by
    obtain ⟨q, hq, h₀, hqx, hg⟩ := t.gap x hx
    have h₁ : 0 < 1 + t.M := by linarith [t.pos]
    exact ⟨q, hq, h₀, hqx, hg.trans (div_le_div_of_nonneg_right h h₁.le)⟩

@[simp] theorem mono_M (t : Mesh ε) (h : ε ≤ ε') : (t.mono h).M = t.M := rfl

@[simp] theorem mono_Q (t : Mesh ε) (h : ε ≤ ε') : (t.mono h).Q = t.Q := rfl

/-- The mesh of a prescribed step `h ≤ ε / (1 + M)` below the cutoff `M`: the points `i h`
for `i ≤ ⌊M / h⌋`. -/
def ofStep {M h : ℝ} (hM : 0 < M) (hh : 0 < h) (hle : h ≤ ε / (1 + M)) : Mesh ε where
  M := M
  pos := hM
  Q := (Finset.range (⌊M / h⌋₊ + 1)).image fun i : ℕ => (i : ℝ) * h
  gap x hx := by
    have hl := Nat.floor_mono (div_le_div_of_nonneg_right hx.2 hh.le)
    refine ⟨⌊x / h⌋₊ * h, Finset.mem_image.mpr
      ⟨⌊x / h⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le hl), rfl⟩, by positivity, ?_, ?_⟩
    · exact (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hx.1 hh.le))
    · have := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (x / h))
      linarith

/-- The mesh of a prescribed step has at most `⌊M / h⌋ + 1` points. -/
theorem card_ofStep_le {M h : ℝ} (hM : 0 < M) (hh : 0 < h) (hle : h ≤ ε / (1 + M)) :
    (ofStep hM hh hle).Q.card ≤ ⌊M / h⌋₊ + 1 :=
  Finset.card_image_le.trans (Finset.card_range _).le

/-- Every point of the mesh of a prescribed step is an integer multiple of the step. -/
theorem mem_ofStep {M h : ℝ} {hM : 0 < M} {hh : 0 < h} {hle : h ≤ ε / (1 + M)} {q : ℝ}
    (hq : q ∈ (ofStep hM hh hle).Q) : ∃ i : ℕ, q = i * h := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
  exact ⟨i, rfl⟩

end Flags.Increment.Mesh

namespace Volume.Thresholds

open Flags

variable {ι : Type*} {A : ι → Decay} {σ₀ σ : ℝ}

/-- **Thresholds at `σ₀` serve for every `σ ≥ σ₀`.** The cutoff, the strikes and the tail
estimates are the same. -/
def widen (t : Thresholds A σ₀) (hσ : σ₀ ≤ σ) : Thresholds A σ where
  positive := t.positive.trans_le hσ
  mesh := t.mesh.mono (by gcongr; exact t.positive.le)
  range := t.range
  small j := ⟨(t.small j).1, (t.small j).2.trans (by gcongr; exact t.positive.le)⟩

@[simp] theorem widen_mesh_M (t : Thresholds A σ₀) (hσ : σ₀ ≤ σ) :
    (t.widen hσ).mesh.M = t.mesh.M := rfl

@[simp] theorem widen_mesh_Q (t : Thresholds A σ₀) (hσ : σ₀ ≤ σ) :
    (t.widen hσ).mesh.Q = t.mesh.Q := rfl

/-- The allowance only grows with the accuracy. -/
theorem allowance_le_widen (t : Thresholds A σ₀) (hσ : σ₀ ≤ σ) :
    t.allowance ≤ (t.widen hσ).allowance := by
  have h₁ : 0 < 1 + t.mesh.M := by linarith [t.mesh.pos]
  unfold allowance
  rw [widen_mesh_M]
  gcongr
  exact t.positive.le

end Volume.Thresholds

end

end SectionConjecture.LogBound
