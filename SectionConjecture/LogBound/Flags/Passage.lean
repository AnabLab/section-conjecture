import SectionConjecture.LogBound.Flags.Assembly
import SectionConjecture.LogBound.Flags.Windows

/-!
# One finite stage of (17.3)

The cloud limit has already been taken when choosing the samples at
scale k. Only real numbers need to converge in k. In particular the
space, the registers and the number of windows may all vary with k.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Flags

open Test

noncomputable section

variable {h d R t : ℕ} {η₀ C D δ : ℝ}

/-- The geometric measurements at one scale k in §23 (`sec:choose5`).
The anchor entry is already squared. -/
structure Targets (h d : ℕ) where
  anchor : Request h d → Test → ℝ
  geometric : Request h d → Test → ℝ

/-- Agreement with the prescribed geometric family at one scale.
One sample is used at every test of a request, including V. -/
structure Targets.Fits (a : Targets h d) (z : Request h d → Matched) (σ : ℝ) : Prop where
  anchor : ∀ ν j, ((z ν).sample.readings j).anchorSq = a.anchor ν j
  geometric : ∀ ν j, rms ((z ν).w j).geometric = a.geometric ν j
  bounds : ∀ ν j, ((z ν).w j).Bounds j σ

/-- Limits of the geometric calculations in §23. The convergence
filter is shared with the estimates on the finite windows. -/
structure Limits (l : Filter ℕ) (a : ℕ → Targets h d)
    (g : Request h d → Test → Reading) : Prop where
  anchor : ∀ ν j, Tendsto (fun k => (a k).anchor ν j) l (𝓝 (g ν j).anchorSq)
  geometric : ∀ ν j, Tendsto (fun k => (a k).geometric ν j) l (𝓝 (g ν j).rms)

variable {l : Filter ℕ} {a : ℕ → Targets h d} {g : Request h d → Test → Reading}

/-- §23, last paragraph of the proof of Theorem 19.1 (`thm:pair5`).
The finite stage can be picked simultaneously over the whole list.
The small errors can depend on k, with no prescribed rate. -/
theorem Limits.compared (lim : Limits l a g) (hδ : 0 < δ)
    {e : ℕ → ℝ} (he : Tendsto e l (𝓝 0)) :
    ∀ᶠ k in l, ∀ z, (a k).Fits z (δ / 100 + e k) →
      ∀ ν, Compared δ (g ν) (z ν).sample.readings := by
  have hsmall : 0 < δ / 100 := by positivity
  have hall : ∀ᶠ k in l, ∀ ν j,
      |(a k).anchor ν j - (g ν j).anchorSq| < δ ∧
      |(a k).geometric ν j - (g ν j).rms| < δ / 100 := by
    refine eventually_all.mpr fun ν => eventually_all.mpr fun j => ?_
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp (lim.anchor ν j) δ hδ).and
        (Metric.tendsto_nhds.mp (lim.geometric ν j) _ hsmall)
  filter_upwards [hall, he.eventually_lt_const hsmall] with k hk hk' z hz ν
  refine ⟨fun j => ?_, fun j hj => ?_, ?_⟩
  · rw [hz.anchor]
    exact (hk ν j).1.le
  · rw [(z ν).exact_rms]
    have h₁ := (hz.bounds ν j).upper hj
    rw [hz.geometric] at h₁
    linarith only [hδ, h₁, (abs_lt.mp (hk ν j).2).2, hk']
  · rw [(z ν).exact_rms]
    have h₁ := (hz.bounds ν V).lower rfl
    rw [hz.geometric] at h₁
    linarith only [hδ, h₁, (abs_lt.mp (hk ν V).2).1, hk']

/-- The finite law of (17.3) (`eq:comparisons`). Choose a single k,
then take the uniform law at that k separately for each receiver.
No limit of the receiving points is taken. -/
theorem Geometry.transfer (s : Geometry h d R t η₀ C D) [l.NeBot]
    (lim : Limits l a s.g) (hδ : 0 < δ)
    {e : ℕ → ℝ} (he : Tendsto e l (𝓝 0))
    (hex : ∀ᶠ k in l, ∃ z, (a k).Fits z (δ / 100 + e k)) :
    ∀ ν, Nonempty (Transfer s ν δ) := by
  obtain ⟨k, ⟨z, hz⟩, hk⟩ := (hex.and (lim.compared hδ he)).exists
  intro ν
  have hc := hk z hz ν
  exact ⟨⟨(z ν).sample.readings, (z ν).sample.law, hc.anchor, hc.forward H (by decide),
    fun j _ hj => hc.forward j hj, hc.reverse⟩⟩

end
end SectionConjecture.LogBound.Flags
