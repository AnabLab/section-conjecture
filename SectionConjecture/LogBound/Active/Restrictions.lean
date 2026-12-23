import SectionConjecture.LogBound.Active.Arrows

/-!
# The two directions of the restriction estimate

Section 14, (14.6) (`eq:size`), applied in Lemma 17.1 (`lem:table`).
Only the common-centre upper bounds use filtered retractions.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid PadCalculus ValuedLattice Availability
open FlagInterpolation hiding ht Maps

namespace SectionConjecture.LogBound.Active

noncomputable section

variable [M : World] [Arith M] [BandRules M]
variable {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)
variable {ι : Type} [DecidableEq ι] [Fintype ι] [FrameIx ι]
variable {κ : Type} [DecidableEq κ] [Fintype κ] [FrameIx κ]
variable {J : Band} {X : Case ι} {Y : Case κ} {P : ℕ}
variable {w : ι → ℝ} {v : κ → ℝ}

/-- Right side of (14.6). -/
def charge (w : ι → ℝ) (X : Case ι) (r η : ℝ) : ℝ :=
  2 * ∑ j, (r - w j) +
  2 * (η * FlagInterpolation.ht X.F + (1 - η) * FlagInterpolation.ht X.G)

/-- Lower bound on the actual restriction. No splitting or
simultaneous-frame estimate enters this direction. -/
theorem induced (h : m.Generic β) (hw : Wide k (OrientationData.margin P) J)
    (hx : Markers k X w) (hy : Markers k Y v) (gx : X.Costs k P) (gy : Y.Good k)
    {f : Matrix κ ι (★ ℤ)} (hf : MaxEntry (Subpower k) (f.map zReal))
    (hl : Lowers w v (f.map zReal))
    (hF : FlagInterpolation.Maps X.F Y.F ((f.map zReal).map cxMap))
    (hG : FlagInterpolation.Maps X.G Y.G ((f.map zReal).map cxMap)) :
    charge w X (st (J.right (sLog k))) (length m β) ≤
      st (size (pull (J.zMap f) ((measure m h).run J Y))) := by
  have a := arrow m h hw.1 hx hy gx.good gy hf hl hF hG
  have small := (Valid.line hw.1 ι).narrow
  unfold charge
  rw [← marked_size m h hw gx hx]
  exact (size_limited _ small).st_mono (size_limited _ small) (size_mono a.le_pull)

/-- On the common centre the active and dormant retractions can differ.
The real weight-compatible retraction need not preserve either flag. -/
theorem restriction (h : m.Generic β) (hw : Wide k (OrientationData.margin P) J)
    (hx : Markers k X w) (hy : Markers k Y v) (gx : X.Costs k P) (gy : Y.Costs k P)
    {f : Matrix κ ι (★ ℤ)} (hf : MaxEntry (Subpower k) (f.map zReal))
    (hl : Lowers w v (f.map zReal)) {r : Matrix ι κ (★ ℝ)}
    (hr : r * (f.map zReal) = 1) (hb : MaxEntry (Subpower k) r) (hv : Lowers v w r)
    (hF : SplitMono (Poly (swell k β)) X.F Y.F ((f.map zReal).map cxMap))
    (hG : SplitMono (Poly k) X.G Y.G ((f.map zReal).map cxMap)) :
    st (size (pull (J.zMap f) ((measure m h).run J Y))) =
      charge w X (st (J.right (sLog k))) (length m β) := by
  have split : X.Into k β Y (f.map zReal) :=
    ⟨hf, hF, hG, comparison m.huge_k hx hy hf hl, r, hr, comparison m.huge_k hy hx hb hv⟩
  rw [(measure m h).into hw gx gy split]
  exact marked_size m h hw gx hx

/-- The corresponding quotient calculation with separate filtered
sections and a real weight-compatible section. -/
theorem quotient (h : m.Generic β) (hw : Wide k (OrientationData.margin P) J)
    (hx : Markers k X w) (hy : Markers k Y v) (gx : X.Costs k P) (gy : Y.Costs k P)
    {f : Matrix κ ι (★ ℤ)} (hf : MaxEntry (Subpower k) (f.map zReal))
    (hl : Lowers w v (f.map zReal)) {r : Matrix ι κ (★ ℝ)}
    (hr : (f.map zReal) * r = 1) (hb : MaxEntry (Subpower k) r) (hv : Lowers v w r)
    (hF : SplitEpi (Poly (swell k β)) X.F Y.F ((f.map zReal).map cxMap))
    (hG : SplitEpi (Poly k) X.G Y.G ((f.map zReal).map cxMap)) :
    st (size (push (J.zMap f) ((measure m h).run J X))) =
      charge v Y (st (J.right (sLog k))) (length m β) := by
  have split : X.Onto k β Y (f.map zReal) :=
    ⟨hf, hF, hG, comparison m.huge_k hx hy hf hl, r, hr, comparison m.huge_k hy hx hb hv⟩
  rw [(measure m h).onto hw gx gy split]
  exact marked_size m h hw gy hy

end

end SectionConjecture.LogBound.Active
