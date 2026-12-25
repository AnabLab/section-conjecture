import SectionConjecture.LogBound.JointPlan.Centres.Transfer

/-!
# One upper row at one grid position from standard tapes

Lemma 17.1 (`lem:table`), `blueprint/Proof-RankTable.md`, "How do the bounds pass to the grids?".
At a grid position of an upper row the chart is the internal matrix of a standard integral
matrix, the two ambient flags are internal flags of standard flags, and the tape before the jets
is the internal flag of a standard tape. `Input.of_star` builds the row's `Input` from:

* standard statements on these tapes at the index: ranges, the inclusions and equalities of
  `Input.of_tapes`, one count of dimensions per order, and step retractions of the chart on both
  flags at every level (`Retracts`), with entry bounds `ba` and `bd`;
* one standard bound on the integral entries of the chart;
* the internal statements that do not come from a single index: the size, the room of the band,
  the costs of the case, the markers with lowering and reflection, the uncut length, and the
  polynomial bounds on `ba` and `bd`.

`retracts_asFlt_all` passes the step retractions from the standard levels to all levels of the
internal flags.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open RankProfiles RankTests PadCalculus Availability Active Construction
open Module Matrix

section Retractions

/-- A left inverse of a chart that keeps one subspace, with a bound on its entries. -/
def Retracts {T D : Type} [Fintype T] [Fintype D] [DecidableEq D] (G : Matrix T D ℂ)
    (F : Submodule ℂ (T → ℂ)) (b : ℝ) : Prop :=
  ∃ r : Matrix D T ℂ, r * G = 1 ∧ (∀ y ∈ F, G *ᵥ (r *ᵥ y) ∈ F) ∧ ∀ a c, ‖r a c‖ ≤ b

theorem retracts_asFlt (t : ℤ) : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] [Fintype I]
    [Fintype J] [DecidableEq J] (G : iMat ℂ I J) (F : iFlt ℂ I) (b : ★ ℝ),
    ☆(Retracts G (F t) b) →
    ∃ r : Matrix J I (★ ℂ), r * asMat ℂ I J G = 1 ∧
      (∀ y ∈ asFlt ℂ I F t, asMat ℂ I J G *ᵥ (r *ᵥ y) ∈ asFlt ℂ I F t) ∧
      ∀ a c, cnorm (r a c) ≤ b := by
  eventually M =>
  intro I J _ _ _ _ _ G F b h
  obtain ⟨r, hr⟩ : ∃ r : iMat ℂ J I, ☆(r * G = 1 ∧ (∀ y ∈ F t, G *ᵥ (r *ᵥ y) ∈ F t) ∧
      ∀ a c, ‖r a c‖ ≤ b) := by
    transfer [h]
    unfold Retracts at h
    exact h
  refine ⟨asMat ℂ J I r, ?_, ?_, ?_⟩
  · rw [‡(asMat_mul ℂ) J I J r G, ‡(asMat_one ℂ) J]
    congr 1
    transfer [hr]
    exact hr.1
  · have key : ∀ x : iVec ℂ I, asVec ℂ I x ∈ asFlt ℂ I F t →
        asMat ℂ I J G *ᵥ (asMat ℂ J I r *ᵥ asVec ℂ I x) ∈ asFlt ℂ I F t := by
      intro x hx
      rw [‡(asMat_mulVec ℂ) J I r x, ‡(asMat_mulVec ℂ) I J G _]
      rw [asFlt_apply, ‡(asSub_mem ℂ) I _ _, ‡(star_intCast t)] at hx ⊢
      transfer [hr, hx]
      exact hr.2.1 _ hx
    exact (‡(forall_asVec ℂ) I (fun y => y ∈ asFlt ℂ I F t →
      asMat ℂ I J G *ᵥ (asMat ℂ J I r *ᵥ y) ∈ asFlt ℂ I F t)).2 key
  · intro a c
    rw [asMat_apply]
    transfer [hr]
    exact hr.2.2 _ _

theorem retracts_asFlt_at (N : ℕ) (j : Fin (2 * N + 2)) : ∀ᵂ M, ∀ (I J : Type) [FrameIx I]
    [FrameIx J] [Fintype I] [Fintype J] [DecidableEq J] (G : iMat ℂ I J) (F : iFlt ℂ I)
    (b : ★ ℝ), ☆(∀ t : ℤ, Retracts G (F t) b) →
    ∃ r : Matrix J I (★ ℂ), r * asMat ℂ I J G = 1 ∧
      (∀ y ∈ asFlt ℂ I F ((j : ℤ) - N),
        asMat ℂ I J G *ᵥ (r *ᵥ y) ∈ asFlt ℂ I F ((j : ℤ) - N)) ∧
      ∀ a c, cnorm (r a c) ≤ b := by
  eventually M =>
  intro I J _ _ _ _ _ G F b h
  refine ‡(retracts_asFlt ((j : ℤ) - N)) I J G F b ?_
  transfer [h]
  exact h _

/-- Step retractions at every standard level give them at every level of the transfer. -/
theorem retracts_asFlt_all (N : ℕ) : ∀ᵂ M, ∀ (I J : Type) [FrameIx I]
    [FrameIx J] [Fintype I] [Fintype J] [DecidableEq J] (G : iMat ℂ I J) (F : iFlt ℂ I)
    (b : ★ ℝ), ☆(FlagInterpolation.Fits N F) → ☆(∀ t : ℤ, Retracts G (F t) b) →
    ∀ t : ℤ, ∃ r : Matrix J I (★ ℂ), r * asMat ℂ I J G = 1 ∧
      (∀ y ∈ asFlt ℂ I F t, asMat ℂ I J G *ᵥ (r *ᵥ y) ∈ asFlt ℂ I F t) ∧
      ∀ a c, cnorm (r a c) ≤ b := by
  filter_upwards [Filter.eventually_all.2 fun j => retracts_asFlt_at N j, fits_asFlt N]
    with M h hfit
  intro _ I J _ _ _ _ _ G F b hF hr t
  have hf := hfit I F hF
  have key : ∀ s : ℤ, -(N : ℤ) ≤ s → s ≤ N + 1 → ∃ r : Matrix J I (★ ℂ),
      r * asMat ℂ I J G = 1 ∧
      (∀ y ∈ asFlt ℂ I F s, asMat ℂ I J G *ᵥ (r *ᵥ y) ∈ asFlt ℂ I F s) ∧
      ∀ a c, cnorm (r a c) ≤ b := by
    intro s h₁ h₂
    have hs : s = ((⟨(s + N).toNat, by omega⟩ : Fin (2 * N + 2)) : ℤ) - N := by
      simp only
      omega
    rw [hs]
    exact h _ I J G F b hr
  rcases le_or_gt t (-(N : ℤ)) with ht | ht
  · obtain ⟨r, h₁, -, h₃⟩ := key (-(N : ℤ)) le_rfl (by omega)
    refine ⟨r, h₁, fun y _ => ?_, h₃⟩
    have htop : asFlt ℂ I F t = ⊤ := top_le_iff.1 (hf.lo ▸ hf.anti ht)
    rw [htop]
    exact Submodule.mem_top
  rcases le_or_gt t (N + 1) with ht' | ht'
  · exact key t ht.le ht'
  · obtain ⟨r, h₁, -, h₃⟩ := key (N + 1) (by omega) le_rfl
    refine ⟨r, h₁, fun y hy => ?_, h₃⟩
    have hbot : asFlt ℂ I F t = ⊥ := le_bot_iff.1 (hf.hi ▸ hf.anti ht'.le)
    rw [hbot, Submodule.mem_bot] at hy ⊢
    simp [hy]

/-- An inclusion at one of finitely many standard levels holds for the transfers. -/
theorem le_asFlt_at {R : ℕ} (s : Fin R → ℤ) (j : Fin R) : ∀ᵂ M, ∀ (I : Type) [FrameIx I]
    [Finite I] (F G : iFlt ℂ I), ☆(∀ j : Fin R, F (s j) ≤ G (s j)) →
      asFlt ℂ I F (s j) ≤ asFlt ℂ I G (s j) := by
  eventually M =>
  intro I _ _ F G h
  refine ‡(le_asFlt (s j)) I F G ?_
  transfer [h]
  exact h j

/-- Finitely many standard inclusions hold for the transfers at once. -/
theorem les_asFlt {R : ℕ} (s : Fin R → ℤ) : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Finite I]
    (F G : iFlt ℂ I), ☆(∀ j : Fin R, F (s j) ≤ G (s j)) →
      ∀ j : Fin R, asFlt ℂ I F (s j) ≤ asFlt ℂ I G (s j) := by
  filter_upwards [Filter.eventually_all.2 fun j => le_asFlt_at s j] with M h
  intro _ I _ _ F G hc j
  exact h j I F G hc

end Retractions

section Upper

/-- Lemma 17.1, one upper row at one grid position, from standard tapes at its index: the chart
`A`, the active and dormant flags `Fa` and `Fd`, and the tape `B` before the jets. -/
theorem Input.of_star {h d R : ℕ} (H : Ranks.Hodge h d R) (a : Row) (n Na Nd C : ℕ) :
    ∀ᵂ M, ∀ [BandRules M] (I J : Type) [FrameIx I] [FrameIx J] [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (A : iMat ℤ I J) (Fa Fd : iFlt ℂ I) (B : iFlt ℂ J)
      (ba bd : ★ ℝ) {k β : ★ ℝ} {P : ℕ} {L : Band} {x : Data} {v : I → ℝ} {Y : Case I}
      {w : J → ℝ},
      Huge k → 0 < st β → Wide k (OrientationData.margin P) L → Y.Costs k P →
      Y.F = asFlt ℂ I Fa → Y.G = asFlt ℂ I Fd → (∀ j, |v j| ≤ P) →
      Lowers w v ((asMat ℤ I J A).map zReal) → Reflects w v ((asMat ℤ I J A).map zReal) →
      gross w (asFlt ℂ J B) (FlagInterpolation.pull (complexChart (asMat ℤ I J A)) Y.G)
        (st (L.right (sLog k))) (x .eta) ≤ raw H a x →
      Poly (swell k β) ba → Poly k bd →
      ☆(∀ i j, |A i j| ≤ C) →
      ☆(FlagInterpolation.Fits n B) → ☆(FlagInterpolation.Fits Na Fa) →
      ☆(FlagInterpolation.Fits Nd Fd) →
      ☆(∀ j : Fin R, FlagInterpolation.pull (A.map (Int.cast : ℤ → ℂ)) Fa (j.val + 1) ≤
        B (j.val + 1)) →
      ☆(∀ t : ℤ, t ≤ 0 ∨ (R : ℤ) < t →
        B t = FlagInterpolation.pull (A.map (Int.cast : ℤ → ℂ)) Fa t) →
      ☆(∀ j : Fin R, charge a (H.costs.jets j) +
        finrank ℂ (FlagInterpolation.pull (A.map (Int.cast : ℤ → ℂ)) Fa (j.val + 1)) ≤
          0 + finrank ℂ (B (j.val + 1))) →
      ☆(∀ t : ℤ, Retracts (A.map (Int.cast : ℤ → ℂ)) (Fa t) ba) →
      ☆(∀ t : ℤ, Retracts (A.map (Int.cast : ℤ → ℂ)) (Fd t) bd) →
      Input (k := k) H a x P β L v Y (asMat ℤ I J A) := by
  eventually M =>
  intro _ I J _ _ _ _ _ _ A Fa Fd B ba bd k β P L x v Y w hk hβ hW hY hYF hYG hv hl hr hlen
    hba hbd hC hB hFa hFd hle hout hrank hra hrd
  have hf := ‡(complexChart_asMat) I J A
  obtain ⟨G, hG⟩ : ∃ G : iMat ℂ I J, G = ✧(A.map (Int.cast : ℤ → ℂ)) := ⟨_, rfl⟩
  have hf' : complexChart (asMat ℤ I J A) = asMat ℂ I J G := by rw [hf, hG]
  have hpF : FlagInterpolation.pull (complexChart (asMat ℤ I J A)) Y.F =
      asFlt ℂ J ✧(FlagInterpolation.pull (A.map (Int.cast : ℤ → ℂ)) Fa) := by
    rw [hYF]
    exact ‡(pull_asFlt) I J A Fa
  have hpoly : ∀ {u b : ★ ℝ} {r : Matrix J I (★ ℂ)}, Poly u b → (∀ i j, cnorm (r i j) ≤ b) →
      MaxEntry (Poly u) r := by
    intro u b r hb hr i j
    obtain ⟨m, hm⟩ := hb
    exact ⟨m, (hr i j).trans hm⟩
  refine Input.of_tapes hk (le_swell hk hβ) hW hY (abs_le_of_lowers_reflects hl hr hv)
    (subpower_of_abs_le hk (‡(asMat_abs_le C) I J A hC)) hl hr (B := asFlt ℂ J B) (n := n)
    (‡(fits_asFlt n) J B hB) (fun j => ?_) (fun t ht => ?_) hlen (fun j => ?_) (fun t => ?_)
    (fun t => ?_)
  · rw [hpF]
    refine ‡(les_asFlt (fun j : Fin R => (j.val : ℤ) + 1)) J _ B ?_ j
    transfer [hle]
    exact hle
  · rw [hpF]
    refine ‡(eq_asFlt_of_forall R) J B _ ?_ t ht
    transfer [hout]
    exact hout
  · rw [hpF]
    obtain ⟨Fp, hFp⟩ : ∃ Fp : iFlt ℂ J,
        Fp = ✧(FlagInterpolation.pull (A.map (Int.cast : ℤ → ℂ)) Fa) := ⟨_, rfl⟩
    rw [← hFp]
    have hrank' : ☆(∀ j : Fin R, charge a (H.costs.jets j) + finrank ℂ (Fp (j.val + 1)) ≤
        0 + finrank ℂ (B (j.val + 1))) := by
      transfer [hrank, hFp]
      rw [hFp]
      exact hrank
    have := ‡(counts_asFlt (fun j : Fin R => charge a (H.costs.jets j)) (fun _ => 0)
      (fun j : Fin R => (j.val : ℤ) + 1) (fun j : Fin R => (j.val : ℤ) + 1)) J J Fp B
      (by transfer [hrank']; exact hrank') j
    simpa using this
  · have hra' : ☆(∀ t : ℤ, Retracts G (Fa t) ba) := by
      transfer [hra, hG]
      rw [hG]
      exact hra
    obtain ⟨r, h₁, h₂, h₃⟩ := ‡(retracts_asFlt_all Na) I J G Fa ba hFa hra' t
    refine ⟨r, hpoly hba h₃, by rw [hf']; exact h₁, ?_⟩
    rw [hYF, hf']
    exact h₂
  · have hrd' : ☆(∀ t : ℤ, Retracts G (Fd t) bd) := by
      transfer [hrd, hG]
      rw [hG]
      exact hrd
    obtain ⟨r, h₁, h₂, h₃⟩ := ‡(retracts_asFlt_all Nd) I J G Fd bd hFd hrd' t
    refine ⟨r, hpoly hbd h₃, by rw [hf']; exact h₁, ?_⟩
    rw [hYG, hf']
    exact h₂

/-- Lemma 17.1, one lower row at one grid position, from standard tapes at its index: the chart
`A`, the active and dormant flags `Fa` and `Fd`, and the tape `B` before the jets. -/
theorem Check.lower_of_star {h d R : ℕ} (H : Ranks.Hodge h d R) (a : Row) (n C : ℕ) :
    ∀ᵂ M, ∀ [BandRules M] (I J : Type) [FrameIx I] [FrameIx J] [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (A : iMat ℤ I J) (Fa Fd : iFlt ℂ I) (B : iFlt ℂ J)
      {k β : ★ ℝ} {P : ℕ} {L : Band} {x : Data} {v : I → ℝ} {Y : Case I} {w : J → ℝ},
      Huge k → Wide k (OrientationData.margin P) L → Y.Costs k P →
      Y.F = asFlt ℂ I Fa → Y.G = asFlt ℂ I Fd → (∀ j, |w j| ≤ P) →
      Lowers w v ((asMat ℤ I J A).map zReal) →
      raw H a x ≤ gross w (asFlt ℂ J B)
        (FlagInterpolation.pull (complexChart (asMat ℤ I J A)) Y.G)
        (st (L.right (sLog k))) (x .eta) →
      ☆(∀ i j, |A i j| ≤ C) →
      ☆(Function.Injective (A.map (Int.cast : ℤ → ℂ)).mulVec) →
      ☆(FlagInterpolation.Fits n B) →
      ☆(∀ j : Fin R, FlagInterpolation.pull (A.map (Int.cast : ℤ → ℂ)) Fa (j.val + 1) ≤
        B (j.val + 1)) →
      ☆(∀ t : ℤ, t ≤ 0 ∨ (R : ℤ) < t →
        B t = FlagInterpolation.pull (A.map (Int.cast : ℤ → ℂ)) Fa t) →
      ☆(∀ j : Fin R, relations a (j.val + 1) + finrank ℂ (B (j.val + 1)) ≤
        ambient a (H.costs.jets j) +
          finrank ℂ (FlagInterpolation.pull (A.map (Int.cast : ℤ → ℂ)) Fa (j.val + 1))) →
      Check (k := k) .lower H a x P β L v Y (asMat ℤ I J A) := by
  eventually M =>
  intro _ I J _ _ _ _ _ _ A Fa Fd B k β P L x v Y w hk hW hY hYF hYG hw hl hlen hC hinj hB
    hle hout hrank
  have hf := ‡(complexChart_asMat) I J A
  obtain ⟨G, hG⟩ : ∃ G : iMat ℂ I J, G = ✧(A.map (Int.cast : ℤ → ℂ)) := ⟨_, rfl⟩
  have hf' : complexChart (asMat ℤ I J A) = asMat ℂ I J G := by rw [hf, hG]
  have hpF : FlagInterpolation.pull (complexChart (asMat ℤ I J A)) Y.F =
      asFlt ℂ J ✧(FlagInterpolation.pull (A.map (Int.cast : ℤ → ℂ)) Fa) := by
    rw [hYF]
    exact ‡(pull_asFlt) I J A Fa
  have hinj' : Function.Injective (complexChart (asMat ℤ I J A)).mulVec := by
    rw [hf']
    refine (‡(asMat_mulVec_injective ℂ) I J G).2 ?_
    transfer [hinj, hG]
    rw [hG]
    exact hinj
  refine Check.lower_of_tapes hk hW hY hw hinj'
    (subpower_of_abs_le hk (‡(asMat_abs_le C) I J A hC)) hl (B := asFlt ℂ J B) (n := n)
    (‡(fits_asFlt n) J B hB) (fun j => ?_) (fun t ht => ?_) hlen (fun j => ?_)
  · rw [hpF]
    refine ‡(les_asFlt (fun j : Fin R => (j.val : ℤ) + 1)) J _ B ?_ j
    transfer [hle]
    exact hle
  · rw [hpF]
    refine ‡(eq_asFlt_of_forall R) J B _ ?_ t ht
    transfer [hout]
    exact hout
  · rw [hpF]
    obtain ⟨Fp, hFp⟩ : ∃ Fp : iFlt ℂ J,
        Fp = ✧(FlagInterpolation.pull (A.map (Int.cast : ℤ → ℂ)) Fa) := ⟨_, rfl⟩
    rw [← hFp]
    have hrank' : ☆(∀ j : Fin R, relations a (j.val + 1) + finrank ℂ (B (j.val + 1)) ≤
        ambient a (H.costs.jets j) + finrank ℂ (Fp (j.val + 1))) := by
      transfer [hrank, hFp]
      rw [hFp]
      exact hrank
    have := ‡(counts_asFlt (fun j : Fin R => relations a (j.val + 1))
      (fun j : Fin R => ambient a (H.costs.jets j))
      (fun j : Fin R => (j.val : ℤ) + 1) (fun j : Fin R => (j.val : ℤ) + 1)) J J B Fp
      (by transfer [hrank']; exact hrank') j
    omega

end Upper

end
end SectionConjecture.LogBound.JointPlan.Centres
