import SectionConjecture.LogBound.Active.Arrows
import SectionConjecture.LogBound.JointPlan.Centres.ProbePairing
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.Reindexing
import OAI.AlgebraicGeometry.ZilberPink.Availability.CaseOps
import OAI.AlgebraicGeometry.ZilberPink.Availability.GaugeOperations
import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Reindex
import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Rules

/-!
# Two measured blocks in the full ambient register

Combine the measured states before imposing any diagonal or quotient.
Both flags must be carried on every vector by the same permutation.
The block and ambient choices of binary gauge may differ. The arrows
in both directions use only equality of the real marker exponents.

See trmark 7–63 and trrank 45–98.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.ProbePairing

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Groups Nonstandard Grid PadCalculus ValuedLattice Availability
open Active MatrixApprox

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} {m : GridSystem k a c}
variable {ι : Type} [DecidableEq ι] [Fintype ι] [FrameIx ι]
variable {κ : Type} [DecidableEq κ] [Fintype κ] [FrameIx κ]
variable {α : Type} [DecidableEq α] [Fintype α] [FrameIx α]
variable {J : Band} {X : Case ι} {Y : Case κ} {Z : Case α}
variable {w : ι → ℝ} {v : κ → ℝ} {u : α → ℝ}

open FlagInterpolation (ReindexesFlags)

omit [FrameIx ι] [FrameIx κ] in
/-- The block diagonal binary gauge realizes the concatenated markers. -/
theorem markers_sum (hx : Markers k X w) (hy : Markers k Y v) :
    Markers k (X.sum Y) (Sum.elim w v) := by
  obtain ⟨n, hn, hw⟩ := hx
  obtain ⟨r, hr, hv⟩ := hy
  refine ⟨Sum.elim n r, ?_, ?_⟩
  · rw [Case.sum, glSum_val, hn, hr]
    ext i j
    cases i <;> cases j <;> simp [Matrix.diagonal_apply]
  · rintro (i|j)
    · exact hw i
    · exact hv j

omit [BandRules M] [FrameIx ι] [FrameIx κ] [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ] in
private theorem reindex_symm (e : ι ≃ κ) {F : FlagInterpolation.Tape (★ ℂ) ι}
    {G : FlagInterpolation.Tape (★ ℂ) κ} (h : ReindexesFlags e F G) :
    ReindexesFlags e.symm G F := by
  intro p x
  simpa [Function.comp_assoc] using (h p (x ∘ e)).symm

/-- The exponent condition for the permutation holds entrywise. -/
theorem reindex_arr (h : m.Generic β) (hj : Valid k J) (e : ι ≃ κ)
    (hx : Markers k X w) (hy : Markers k Y v) (gx : X.Good k) (gy : Y.Good k)
    (he : ∀ i, v (e i) = w i)
    (hF : ReindexesFlags e X.F Y.F) (hG : ReindexesFlags e X.G Y.G) :
    Arr (J.reindex e) ((measure m h).run J X) ((measure m h).run J Y) := by
  let : Giant k := ⟨m.huge_k⟩
  refine Active.arrow m h hj hx hy gx gy (f := basisMap _ e) ?_ ?_ ?_ ?_
  · rw [basisMap_map]
    exact max_basisMap _
  · rw [basisMap_map]
    intro j i hji
    rw [basisMap_apply] at hji
    split at hji
    · subst j
      exact (he i).le
    · exact (hji rfl).elim
  · rw [basisMap_map, basisMap_map]
    intro p x hx
    rw [basisMap_mulVec_equiv]
    exact (hF p x).mp hx
  · rw [basisMap_map, basisMap_map]
    intro p x hx
    rw [basisMap_mulVec_equiv]
    exact (hG p x).mp hx

/-- Measurement commutes with coordinate permutations of the marked
pair of flags. The opposite inequality uses the inverse permutation. -/
theorem reindex_measure (h : m.Generic β) (hj : Valid k J) (e : ι ≃ κ)
    (hx : Markers k X w) (hy : Markers k Y v) (gx : X.Good k) (gy : Y.Good k)
    (he : ∀ i, v (e i) = w i)
    (hF : ReindexesFlags e X.F Y.F) (hG : ReindexesFlags e X.G Y.G) :
    push (J.reindex e) ((measure m h).run J X) = (measure m h).run J Y := by
  refine le_antisymm (reindex_arr h hj e hx hy gx gy he hF hG).push_le ?_
  rw [← pull_eq_push (f := J.reindex e.symm) (by simp [← Band.reindex_trans])
    (by simp [← Band.reindex_trans])]
  exact (reindex_arr h hj e.symm hy hx gy gx (fun j => by simpa using (he (e.symm j)).symm)
    (reindex_symm e hF) (reindex_symm e hG)).le_pull

/-- Stitch the two representatives and change the character labels
once. The result represents the ambient case on this very grid. -/
theorem rep_sum (h : m.Generic β) (hj : Valid k J) (e : ι ⊕ κ ≃ α)
    (hx : Markers k X w) (hy : Markers k Y v) (hz : Markers k Z u)
    (gx : X.Good k) (gy : Y.Good k) (gz : Z.Good k)
    (he : ∀ i, u (e i) = Sum.elim w v i)
    (hF : ReindexesFlags e (X.sum Y).F Z.F) (hG : ReindexesFlags e (X.sum Y).G Z.G)
    {x : (J.line ι).Register a} {y : (J.line κ).Register a}
    {r : Relabel (J.line (ι ⊕ κ)) (J.line α)} (hr : r.Mirrors (J.reindex e))
    (rx : m.toRegisterModel.Rep x ((measure m h).run J X))
    (ry : m.toRegisterModel.Rep y ((measure m h).run J Y)) :
    m.toRegisterModel.Rep (r.play (Band.stitch (x.pack y))) ((measure m h).run J Z) := by
  let : Giant k := ⟨m.huge_k⟩
  rw [← reindex_measure h hj e (markers_sum hx hy) hz (gx.sum gy) gz he hF hG,
    (measure m h).sum hj gx gy]
  exact (rx.pair ry).play hr

end

end SectionConjecture.LogBound.JointPlan.ProbePairing
