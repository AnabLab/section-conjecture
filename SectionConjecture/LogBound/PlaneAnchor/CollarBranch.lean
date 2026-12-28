import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Topology.Homotopy.Lifting
import SectionConjecture.LogBound.PlaneAnchor.FermatNode
import SectionConjecture.LogBound.PlaneAnchor.SignedLift

/-!
# Continue the two local branches on the right half-plane

Prefix III of the log bound. Apply this once for each sign, along the
same path of values. Both branches then meet again over zero.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Filter Topology

/-- A nonempty convex set is contractible. A copy of `Convex.contractibleSpace`, whose file is
not among the imports. -/
private lemma contractibleSpace_of_convex {U : Set ℂ} (hU : Convex ℝ U) {x : ℂ} (hx : x ∈ U) :
    ContractibleSpace U := by
  refine
    (contractible_iff_id_nullhomotopic U).2 ⟨⟨x, hx⟩,
      ⟨⟨⟨fun q ↦ ⟨q.1.1 • x + (1 - q.1.1) • (q.2 : ℂ), ?_⟩, ?_⟩, fun x ↦ by simp,
        fun x ↦ by simp⟩⟩⟩
  · exact hU hx q.2.2 q.1.2.1 (sub_nonneg.2 q.1.2.2) (add_sub_cancel _ _)
  · fun_prop

/-- A lift through `p` of the inclusion of a nonempty open convex set `U`, with all values in a
set over which `p` is a covering, is determined by its value at one point. -/
private lemma lift_unique {p : ℂ → ℂ} {s U : Set ℂ} (cov : IsCoveringMapOn p s) (hUs : U ⊆ s)
    (hUo : IsOpen U) (hUc : Convex ℝ U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) {F G : ℂ → ℂ}
    (hF : ContinuousOn F U) (hG : ContinuousOn G U) (hpF : ∀ z ∈ U, p (F z) = z)
    (hpG : ∀ z ∈ U, p (G z) = z) (h₀ : F z₀ = G z₀) : ∀ z ∈ U, F z = G z := by
  have := contractibleSpace_of_convex hUc hz₀
  have := hUo.locallyPathConnectedSpace
  let f : C(U, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hu := (cov.existsUnique_continuousMap_lifts f (a₀ := ⟨z₀, hz₀⟩) (e₀ := F z₀)
    (hpF z₀ hz₀) fun z ↦ hUs z.2).unique
    (y₁ := ⟨U.domRestrict F, continuousOn_iff_continuous_domRestrict.mp hF⟩)
    (y₂ := ⟨U.domRestrict G, continuousOn_iff_continuous_domRestrict.mp hG⟩)
    ⟨rfl, funext fun z ↦ hpF z z.2⟩ ⟨h₀.symm, funext fun z ↦ hpG z z.2⟩
  intro z hz
  exact congrArg (fun g : C(U, ℂ) ↦ g ⟨z, hz⟩) hu

/-- Continue a local inverse of a Fermat summand on the right half-plane
and include its prescribed value at zero. -/
theorem collar_branch {d : ℕ} (hd : 3 ≤ d) {a : ℂ} (ha : a ^ d = -1)
    (u : OpenPartialHomeomorph ℂ ℂ) (hu : a ∈ u.source) (h₀ : u a = 0)
    (hs : ∀ x ∈ u.source, (u x) ^ 2 = deform d a x)
    (ε : ℂ) (he : ε ^ 2 = 1) :
    let D := {z : ℂ | 0 < z.re ∨ z = 0}
    ∃ X : ℂ → ℂ, ContinuousOn X D ∧ X 0 = a ∧
      (∀ z ∈ D, deform d a (X z) = z) ∧
      (∀ᶠ z in 𝓝[D] 0, X z ∈ u.source ∧ u (X z) = ε * z.sqrt) := by
  intro D
  set p := summand d a with hp_def
  have hp : ∀ x, p.eval x = deform d a x := fun x ↦ by simp [hp_def, deform]
  set H : Set ℂ := {z : ℂ | 0 < z.re} with hH_def
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hHc : Convex ℝ H := convex_halfSpace_re_gt 0
  -- `p` is a covering over the open right half-plane.
  have cov : IsCoveringMapOn p.eval H := by
    refine (Polynomial.isCoveringMapOn_eval p).mono ?_
    rintro z (hz : 0 < z.re) ⟨k, hk, hkz⟩
    replace hkz : (summand d a).eval k = z := hkz
    have him : (a ^ d).im = 0 := by rw [ha]; simp
    have hre : (a ^ d).re < 0 := by rw [ha]; simp
    rcases critical hd him hre hk with ⟨-, h0⟩ | h0 <;> rw [hkz] at h0
    · rw [h0, Complex.zero_re] at hz
      exact lt_irrefl _ hz
    · exact lt_asymm hz h0
  -- The local branch `u.symm (ε * √z)` near zero.
  set g : ℂ → ℂ := fun z ↦ ε * z.sqrt with hg_def
  have hgc : ∀ z, 0 ≤ z.re → ContinuousAt g z := fun z hz ↦
    continuousAt_const.mul (Complex.continuousAt_sqrt (Or.inl hz))
  have hg0 : g 0 = 0 := by simp [hg_def]
  have hsq : ∀ z, g z ^ 2 = z := fun z ↦ by
    rw [hg_def, mul_pow, he, one_mul, Complex.sqrt]
    simp
  have htgt : u.target ∈ 𝓝 (g 0) := by
    rw [hg0, ← h₀]
    exact u.open_target.mem_nhds (u.map_source hu)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((hgc 0 (le_refl _)).preimage_mem_nhds htgt)
  set B := Metric.ball (0 : ℂ) r with hB_def
  set L : ℂ → ℂ := fun z ↦ u.symm (g z) with hL_def
  have hLsrc : ∀ z ∈ B, L z ∈ u.source := fun z hz ↦ u.map_target (hball hz)
  have hLu : ∀ z ∈ B, u (L z) = g z := fun z hz ↦ u.right_inv (hball hz)
  have hLp : ∀ z ∈ B, p.eval (L z) = z := fun z hz ↦ by
    rw [hp, ← hs _ (hLsrc z hz), hLu z hz, hsq]
  have hL0 : L 0 = a := by
    change u.symm (g 0) = a
    rw [hg0, ← h₀, u.left_inv hu]
  have hLc : ∀ z ∈ B, 0 ≤ z.re → ContinuousAt L z := fun z hz hre ↦
    (u.continuousAt_symm (hball hz)).comp (hgc z hre)
  -- The base point and the global lift.
  have hr2 : (0 : ℝ) < r / 2 := half_pos hr
  set z₀ : ℂ := ((r / 2 : ℝ) : ℂ) with hz₀_def
  have hz₀H : z₀ ∈ H := by simpa [hH_def, hz₀_def] using hr2
  have hz₀B : z₀ ∈ B := by
    rw [hB_def, Metric.mem_ball, dist_zero_right, hz₀_def, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr2]
    linarith
  have := contractibleSpace_of_convex hHc hz₀H
  have := hHo.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF₀, hFp⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (⟨Subtype.val, continuous_subtype_val⟩ : C(H, ℂ)) (a₀ := ⟨z₀, hz₀H⟩) (e₀ := L z₀)
    (hLp z₀ hz₀B) fun z ↦ z.2
  let X : ℂ → ℂ := fun z ↦ if h : 0 < z.re then F ⟨z, h⟩ else a
  have hXH : ∀ z (h : z ∈ H), X z = F ⟨z, h⟩ := fun z h ↦ dite_eq_left h
  have hXp : ∀ z ∈ H, p.eval (X z) = z := fun z h ↦ by
    rw [hXH z h]; exact congrFun hFp ⟨z, h⟩
  have hXcH : ContinuousOn X H := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert F.continuous using 1
    funext z
    exact hXH z z.2
  -- On the half-ball the global lift is the local branch.
  have hXL : ∀ z ∈ D ∩ B, X z = L z := by
    have hU : ∀ z ∈ H ∩ B, X z = L z := by
      refine lift_unique cov Set.inter_subset_left (hHo.inter Metric.isOpen_ball)
        (hHc.inter (convex_ball 0 r)) ⟨hz₀H, hz₀B⟩ (hXcH.mono Set.inter_subset_left)
        (fun z hz ↦ (hLc z hz.2 (le_of_lt hz.1)).continuousWithinAt)
        (fun z hz ↦ hXp z hz.1) (fun z hz ↦ hLp z hz.2) ?_
      rw [hXH z₀ hz₀H, hF₀]
    rintro z ⟨hz | rfl, hzB⟩
    · exact hU z ⟨hz, hzB⟩
    · rw [hL0]; exact dite_eq_right (by simp)
  have hDB : D ∩ B ∈ 𝓝[D] 0 :=
    inter_mem_nhdsWithin D (Metric.ball_mem_nhds 0 hr)
  refine ⟨X, ?_, dite_eq_right (by simp), ?_, ?_⟩
  · rintro z (hz | rfl)
    · exact (hXcH.continuousAt (hHo.mem_nhds hz)).continuousWithinAt
    · refine (hLc 0 (Metric.mem_ball_self hr) (le_refl _)).continuousWithinAt.congr_of_eventuallyEq
        ?_ (hXL 0 ⟨Or.inr rfl, Metric.mem_ball_self hr⟩)
      filter_upwards [hDB] with z hz using hXL z hz
  · rintro z (hz | rfl)
    · rw [← hp]; exact hXp z hz
    · rw [show X 0 = a from dite_eq_right (by simp)]
      exact SignedLift.deform_self (by omega) a
  · filter_upwards [hDB] with z hz
    rw [hXL z hz]
    exact ⟨hLsrc z hz.2, hLu z hz.2⟩

end SectionConjecture.LogBound.PlaneAnchor.Fermat
