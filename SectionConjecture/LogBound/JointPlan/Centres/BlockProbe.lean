import SectionConjecture.LogBound.JointPlan.Centres.MeasuredSum
import SectionConjecture.LogBound.JointPlan.Centres.ProbeState

/-!
# The two probes for the uncut long list

Choose a measured case for each of the two block probes on the supplied
sheet. The transfers of their ordinary ranges and marker bounds give
all costs needed for this choice. Compare their sum with the case of
the prescribed full display before restricting to the shared columns.

See trrank 45–98.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.ProbeState

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Groups Nonstandard Grid Availability PadCalculus
open FlagInterpolation (Fits ReindexesFlags)
open Active MarkedSystems FormalFlags

/-- Build the case and its representative on a supplied sheet in
one choice. The block marker exponents are the standard parts of the
transferred marker values. -/
theorem exists_block (P : ℕ) : ∀ᵂ M, ∀ [Arith M] [BandRules M] (I : Type) [FrameIx I]
    [DecidableEq I] [Fintype I] {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c)
    (h : m.Generic β) (W : Sheet a) (F G : iFlt ℂ I) (w : iVec ℝ I) (J : Band),
    (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt W j) (m.node j)) →
    ☆(Fits P F) → ☆(Fits P G) → (∀ j, |asVec ℝ I w j| ≤ P) →
    ∃ X : Case I, X.F = asFlt ℂ I F ∧ X.G = asFlt ℂ I G ∧
      Markers k X (fun j => st (asVec ℝ I w j)) ∧ X.Costs k P ∧
      m.toRegisterModel.Rep ((probeAt W P k β F G w).band J)
        ((measure m h).run J X) := by
  eventually M =>
  intro _ _ I _ _ _ k β a c m h W F G w J sound hF hG hw
  have hb : ∀ j, |st (asVec ℝ I w j)| ≤ P := fun j => by
    have hl := (Limited.natCast P).of_abs_le (hw j)
    rw [← st_abs, ← st_natCast P]
    exact hl.abs.st_mono (Limited.natCast P) (hw j)
  obtain ⟨X, hx, hy, hm, hc⟩ := Active.assign m.huge_k hb
    (‡(Centres.fits_asFlt P) I F hF) (‡(Centres.fits_asFlt P) I G hG)
  exact ⟨X, hx, hy, hm, hc,
    ‡(rep_probe P) I m h W F G w J sound hF hG hw hx hy hm (fun _ => rfl) hc⟩

/-- The representative of a long list made from two independent
probes in the same band. The active and dormant equalities concern
all vectors of the two flags. No compatibility of the two choices of
adapted bases with a basis on the long list is assumed. -/
theorem rep_blocks (P : ℕ) : ∀ᵂ M, ∀ [Arith M] [BandRules M]
    (I K L : Type) [FrameIx I] [FrameIx K] [FrameIx L]
    [DecidableEq I] [DecidableEq K] [DecidableEq L] [Fintype I] [Fintype K] [Fintype L]
    {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c) (h : m.Generic β)
    (W : Sheet a) (F G : iFlt ℂ I) (w : iVec ℝ I) (F' G' : iFlt ℂ K) (v : iVec ℝ K)
    (J : Band) (e : I ⊕ K ≃ L) {r : Relabel (J.line (I ⊕ K)) (J.line L)}
    {Z : Case L} {u : L → ℝ},
    (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt W j) (m.node j)) →
    ☆(Fits P F) → ☆(Fits P G) → (∀ j, |asVec ℝ I w j| ≤ P) →
    ☆(Fits P F') → ☆(Fits P G') → (∀ j, |asVec ℝ K v j| ≤ P) →
    Valid k J → Markers k Z u → Z.Good k →
    (∀ j, u (e j) = Sum.elim (fun i => st (asVec ℝ I w i))
      (fun i => st (asVec ℝ K v i)) j) →
    ReindexesFlags e (ModuleFlag.plus (asFlt ℂ I F) (asFlt ℂ K F')) Z.F →
    ReindexesFlags e (ModuleFlag.plus (asFlt ℂ I G) (asFlt ℂ K G')) Z.G →
    r.Mirrors (J.reindex e) →
    m.toRegisterModel.Rep (r.play (Band.stitch (((probeAt W P k β F G w).band J).pack
      ((probeAt W P k β F' G' v).band J)))) ((measure m h).run J Z) := by
  eventually M =>
  intro _ _ I K L _ _ _ _ _ _ _ _ _ k β a c m h W F G w F' G' v J e r Z u
    sound hF hG hw hF' hG' hv hj hz gz he h₁ h₂ hr
  obtain ⟨X, hxF, hxG, hx, gx, rx⟩ :=
    ‡(exists_block P) I m h W F G w J sound hF hG hw
  obtain ⟨Y, hyF, hyG, hy, gy, ry⟩ :=
    ‡(exists_block P) K m h W F' G' v J sound hF' hG' hv
  apply ProbePairing.rep_sum h hj e hx hy hz ⟨P, gx⟩ ⟨P, gy⟩ gz he _ _ hr rx ry
  · simpa only [Case.sum, hxF, hyF] using h₁
  · simpa only [Case.sum, hxG, hyG] using h₂

end

end SectionConjecture.LogBound.JointPlan.ProbeState
