import SectionConjecture.LogBound.JointPlan.Centres.BlockProbe
import OAI.AlgebraicGeometry.ZilberPink.Jet.Power.Reindex

/-!
# Transferring the full block comparison

Use one internal coordinate permutation for the two flags, the
markers and the band map. Its external equivalence is supplied by
`Jet.PowerFrame.mirrored`. Thus the equalities needed for
`ProbeState.rep_blocks` can be checked before transfer.

See trmark 7–63 and trrank 45–98.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.ProbePairing

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Groups Nonstandard Grid PadCalculus ValuedLattice Availability
open FlagInterpolation (ReindexesFlags Fits)
open Active Jet.PowerFrame MatrixApprox MarkedSystems FormalFlags

/-- The coordinate change in all levels of a transferred flag. -/
theorem mirror_flags : ∀ᵂ M, ∀ [Arith M] (I J : Type) [FrameIx I] [FrameIx J] [Finite J]
    (p : Mirror I J) (F : iFlt ℂ I) (G : iFlt ℂ J),
    ☆(ReindexesFlags ⬡(p.inside) F G) →
    ReindexesFlags p.eqv (asFlt ℂ I F) (asFlt ℂ J G) := by
  eventually M =>
  intro _ I J _ _ _ p F G h
  have key (t : ℤ) : ∀ y : J → ★ ℂ, y ∘ p.eqv ∈ asFlt ℂ I F t ↔ y ∈ asFlt ℂ J G t := by
    refine (‡(forall_asVec ℂ) J (fun y => y ∘ p.eqv ∈ asFlt ℂ I F t ↔ y ∈ asFlt ℂ J G t)).mpr ?_
    intro x
    rw [‡(Mirror.vec ℂ) I J p x, asFlt_apply, asFlt_apply,
      ‡(asSub_mem ℂ) I _ _, ‡(asSub_mem ℂ) J _ _]
    unfold fltLevel
    transfer +merge [h]
    rw [h _ _, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  intro t x
  simpa [Function.comp_assoc] using key t (x ∘ p.eqv.symm)

/-- The full flag is the reindexed sum of the two block flags. -/
theorem mirror_sum : ∀ᵂ M, ∀ [Arith M] [BandRules M] (I K L : Type)
    [FrameIx I] [FrameIx K] [FrameIx L] [Finite I] [Finite K] [Finite L]
    (p : Mirror (I ⊕ K) L) (F : iFlt ℂ I) (G : iFlt ℂ K) (H : iFlt ℂ L),
    ☆(ReindexesFlags ⬡(p.inside) (ModuleFlag.plus F G) H) →
    ReindexesFlags p.eqv (ModuleFlag.plus (asFlt ℂ I F) (asFlt ℂ K G)) (asFlt ℂ L H) := by
  eventually M =>
  intro _ _ I K L _ _ _ _ _ _ p F G H h
  rw [‡(asFlt_plus ℂ) I K F G]
  apply ‡mirror_flags _ _ p
  transfer +merge [h]
  exact h

/-- Taking standard parts commutes with reading the concatenated markers. -/
theorem mirror_markers : ∀ᵂ M, ∀ [Arith M] [BandRules M] (I K L : Type)
    [FrameIx I] [FrameIx K] [FrameIx L]
    (p : Mirror (I ⊕ K) L) (w : iVec ℝ I) (v : iVec ℝ K) (u : iVec ℝ L),
    ☆(u ∘ ⬡(p.inside) = Sum.elim w v) →
    ∀ i, st (asVec ℝ L u (p.eqv i)) =
      Sum.elim (fun j => st (asVec ℝ I w j)) (fun j => st (asVec ℝ K v j)) i := by
  eventually M =>
  intro _ _ I K L _ _ _ p w v u h
  have hm : asVec ℝ L u ∘ p.eqv = Sum.elim (asVec ℝ I w) (asVec ℝ K v) := by
    rw [‡(Mirror.vec ℝ) _ L p u, ‡(asVec_sumElim ℝ) I K w v]
    congr 1
    transfer [h]
    exact h
  intro i
  change st ((asVec ℝ L u ∘ p.eqv) i) = _
  rw [hm]
  cases i <;> rfl

/-- Use the very matrix of the internal permutation in the band map. -/
theorem mirror_reindex : ∀ᵂ M, ∀ [Arith M] [BandRules M] (I J : Type) [FrameIx I] [FrameIx J]
    [Finite I] [Finite J] (p : Mirror I J) (B : Band),
    B.reindex p.eqv = B.mapZ ✧(basisMap ℤ ⬡(p.inside)) := by
  eventually M =>
  intro _ _ I J _ _ _ _ p B
  classical
  have he : basisMap (★ ℤ) p.eqv = asMat ℤ J I ✧(basisMap ℤ ⬡(p.inside)) := by
    ext i j
    rw [basisMap_apply]
    split_ifs with h
    · subst i
      lin_transfer [p.same j]
      intro hj
      simp [basisMap_apply, hj]
    · rw [← (toIx J).apply_eq_iff_eq] at h
      lin_transfer [h, p.same j]
      intro hn hj
      simp [basisMap_apply, hj, hn]
  rw [Band.reindex, he, Band.zMap_asMat]

/-- Apply the comparison on the same sheet with the original internal
permutation. Use the active and dormant flags and the marker vector
of the prescribed ambient case. -/
theorem rep_internal (P : ℕ) : ∀ᵂ M, ∀ [Arith M] [BandRules M]
    (I K L : Type) [FrameIx I] [FrameIx K] [FrameIx L]
    [DecidableEq I] [DecidableEq K] [DecidableEq L] [Fintype I] [Fintype K] [Fintype L]
    {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c) (h : m.Generic β)
    (W : Sheet a) (F G : iFlt ℂ I) (w : iVec ℝ I) (F' G' : iFlt ℂ K) (v : iVec ℝ K)
    (F₀ G₀ : iFlt ℂ L) (w₀ : iVec ℝ L) (J : Band)
    (e : ★((⬡(ixOf (I ⊕ K))).α ≃ (⬡(ixOf L)).α))
    {r : Relabel (J.line (I ⊕ K)) (J.line L)} {Z : Case L} {u : L → ℝ},
    (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt W j) (m.node j)) →
    ☆(Fits P F) → ☆(Fits P G) → (∀ j, |asVec ℝ I w j| ≤ P) →
    ☆(Fits P F') → ☆(Fits P G') → (∀ j, |asVec ℝ K v j| ≤ P) →
    Valid k J → Markers k Z u → Z.Good k →
    Z.F = asFlt ℂ L F₀ → Z.G = asFlt ℂ L G₀ → (∀ i, u i = st (asVec ℝ L w₀ i)) →
    ☆(ReindexesFlags e (ModuleFlag.plus F F') F₀) →
    ☆(ReindexesFlags e (ModuleFlag.plus G G') G₀) →
    ☆(w₀ ∘ e = Sum.elim w v) → r.Mirrors (J.mapZ ✧(basisMap ℤ e)) →
    m.toRegisterModel.Rep (r.play (Band.stitch (((ProbeState.probeAt W P k β F G w).band J).pack
      ((ProbeState.probeAt W P k β F' G' v).band J)))) ((measure m h).run J Z) := by
  eventually M =>
  intro _ _ I K L _ _ _ _ _ _ _ _ _ k β a c m h W F G w F' G' v F₀ G₀ w₀ J e r Z u
    sound hF hG hw hF' hG' hv hj hz gz ht hs hu h₁ h₂ he hr
  obtain ⟨p, rfl⟩ := ‡mirrored (I ⊕ K) L e
  refine ‡(ProbeState.rep_blocks P) I K L m h W F G w F' G' v J p.eqv sound
    hF hG hw hF' hG' hv hj hz gz ?_ ?_ ?_ ?_
  · intro i
    rw [hu]
    exact ‡mirror_markers I K L p w v w₀ he i
  · rw [ht]
    exact ‡mirror_sum I K L p F F' F₀ h₁
  · rw [hs]
    exact ‡mirror_sum I K L p G G' G₀ h₂
  · rw [‡mirror_reindex (I ⊕ K) L p J]
    unfold Relabel.Mirrors Band.mapZ at hr ⊢
    transfer +merge [hr]
    exact hr

end

end SectionConjecture.LogBound.JointPlan.ProbePairing
