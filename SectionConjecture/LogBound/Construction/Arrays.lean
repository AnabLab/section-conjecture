import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Recovery
import OAI.NumberTheory.Transcendence.Schanuel.Window.Average
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ArchimedeanSpecialization

/-!
# Sampled arrays at a varying initial phase

Lemma 21.3 (`lem:sampled`) and addendum Proposition `prop:array`.
Apply the compact array metric formula in [M] to the same
sequence of rotations on both sides. The initial phase is free
to change with the cloud index.
-/

namespace SectionConjecture.LogBound.Construction

noncomputable section

open Filter Topology MeasureTheory
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds.FourierGates
open Schanuel Presentation Window Circuit ShiftedLattice CAT
open scoped OAI.Analysis.Harmonic

variable {ι : Type} {w : Board ι} {τ : ι → Circle}

/-- The circle means converge even when every rotation is chosen
after the corresponding mesh size. -/
theorem rotated {l : Filter ι} (hn : Tendsto w.N l atTop) (τ : ι → Circle)
    {f : Circle → ℝ} (hf : Continuous f) :
    Tendsto (fun i => (∑ j : Fin (w.N i), f (τ i * sample j)) / w.N i) l
      (𝓝 (∫ z, f z ∂OAI.Analysis.Harmonic.circleMeasure)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 2) (half_pos hε)
  filter_upwards [hn.eventually_gt_atTop 0,
    ((tendsto_const_div_atTop_nhds_zero_nat (8 : ℝ)).comp hn).eventually (gt_mem_nhds hδ)]
    with i hi hs
  exact (sample_mean_rot_dist_le hf hi (fun _ _ h => (hu (h.trans_lt hs)).le)
    (τ i)).trans_lt (half_lt_self hε)

variable [InterpolationSystem] {F : Pod ι} {c : Pitch F} {s : c.Stock}
  {X : Safe F.C.mood}

/-- Squared distance of two actual arrays. The gate identities
for the two endpoints are supplied separately. -/
theorem sampled (hc : Batch.Cheap F.W.toPace w.all) (hn : Tendsto w.N F.b.U atTop)
    {f g : Circle → s.P X} (hf : Continuous f) (hg : Continuous g)
    {a b : s.P (w.Belt F ◇ X)}
    (ha : ArrayOf (w.Belt F) (pick F.b.U w.all (fun i j => τ i * sample j) f) a)
    (hb : ArrayOf (w.Belt F) (pick F.b.U w.all (fun i j => τ i * sample j) g) b) :
    dist a b ^ 2 = ∫ z, dist (f z) (g z) ^ 2 ∂OAI.Analysis.Harmonic.circleMeasure := by
  have law := compactArrayLaws (s := s) (A := w.Belt F) (X := X)
    (fun i j => τ i * sample j) hc
  apply tendsto_nhds_unique (law.metric hf hg ha hb)
  refine (rotated hn τ ((hf.dist hg).pow 2)).congr fun i => ?_
  rw [show (w.Belt F).dim i = w.N i from rack_dim ..]
  rfl

end
end SectionConjecture.LogBound.Construction
