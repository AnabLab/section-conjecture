import SectionConjecture.LogBound.PlaneAnchor.LimitWeight
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.Hodge.ShortOpposed
import OAI.NumberTheory.Transcendence.Groups.Hodge.Tensor

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LimitWeight

open Matrix OAI.NumberTheory.Transcendence.Groups

/-- Opposition of a weight filtration with steps in degrees `0`, `1`, `2` and two decreasing
filtrations that are `⊤` at `0` and `⊥` at `2`: only the conditions at the jumps remain.
This is `opposed_of_short` shifted by `IsOpposed.shift`. -/
private lemma isOpposed_of_three_grades {V : Type*} [AddCommGroup V] [Module ℂ V]
    {W F G : ℤ → Submodule ℂ V} (mw : Monotone W) (wb : W (-1) = ⊥) (wt : W 2 = ⊤)
    (mf : Antitone F) (fb : F 2 = ⊥) (ft : F 0 = ⊤)
    (mg : Antitone G) (gb : G 2 = ⊥) (gt : G 0 = ⊤)
    (df : Disjoint (W 0) (F 1)) (dg : Disjoint (W 0) (G 1))
    (sf : W 1 ⊔ F 1 = ⊤) (sg : W 1 ⊔ G 1 = ⊤)
    (d : (W 0 ⊔ W 1 ⊓ F 1) ⊓ (W 0 ⊔ W 1 ⊓ G 1) ≤ W 0)
    (s : W 1 ≤ W 0 ⊔ W 1 ⊓ F 1 ⊔ W 1 ⊓ G 1) :
    IsOpposed W F G := by
  have h := (opposed_of_short (W := fun k => W (k + 2)) (F := fun p => F (p + 1))
    (G := fun q => G (q + 1)) (fun _ _ h => mw (by omega)) (by simpa) (by simpa)
    (fun _ _ h => mf (by omega)) (by simpa) (by simpa) (fun _ _ h => mg (by omega))
    (by simpa) (by simpa) (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)
    (by simpa)).shift 1 1
  simpa using h

/-- Let the kernel of `f` meet `K` in `R`. If `f` maps `P, Q ≤ K` to complementary
subspaces, then `P` and `Q` have complementary images in `K / R`. -/
private lemma grade_compl_of_map {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (f : V →ₗ[ℂ] U) {R K P Q : Submodule ℂ V}
    (hk : K ⊓ LinearMap.ker f = R) (hP : P ≤ K) (hQ : Q ≤ K)
    (hc : IsCompl (P.map f) (Q.map f)) :
    (R ⊔ P) ⊓ (R ⊔ Q) ≤ R ∧ K ≤ R ⊔ P ⊔ Q := by
  have hR : R ≤ LinearMap.ker f := hk ▸ inf_le_right
  constructor
  · rintro x ⟨hx, hy⟩
    obtain ⟨r, hr, p, hp, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r', hr', q, hq, e⟩ := Submodule.mem_sup.mp hy
    have hfp : f p = f q := by
      have h := congrArg f e
      rw [map_add, map_add, LinearMap.mem_ker.mp (hR hr), LinearMap.mem_ker.mp (hR hr'),
        zero_add, zero_add] at h
      exact h.symm
    have h0 : f p ∈ P.map f ⊓ Q.map f := ⟨⟨p, hp, rfl⟩, ⟨q, hq, hfp.symm⟩⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at h0
    exact add_mem hr (hk.le ⟨hP hp, LinearMap.mem_ker.mpr h0⟩)
  · intro x hx
    have hfx : f x ∈ P.map f ⊔ Q.map f := by
      rw [hc.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, e⟩ := Submodule.mem_sup.mp hfx
    have hr : x - q - p ∈ R := by
      refine hk.le (Submodule.mem_inf.mpr ⟨sub_mem (sub_mem hx (hQ hq)) (hP hp), ?_⟩)
      rw [LinearMap.mem_ker, map_sub, map_sub, ← e]
      abel
    have h := add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left hr))
      (Submodule.mem_sup_left (Submodule.mem_sup_right hp))) (Submodule.mem_sup_right hq)
    rwa [sub_add_cancel, sub_add_cancel] at h

/-- The three weight grades of the plane limit. The middle one is tested
on the normalization via the rational map B. -/
theorem plane_mhs {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]
    (A : Matrix n n ℂ) (ha : IsRationalPoint ℚ A) (hsq : A.mulVecLin ^ 2 = 0)
    (B : Matrix c n ℂ) (hb : IsRationalPoint ℚ B)
    (hk : LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin = LinearMap.range A.mulVecLin)
    (F : ℤ → Submodule ℂ (n → ℂ)) (hf : Antitone F) (h0 : F 0 = ⊤) (h2 : F 2 = ⊥)
    (hbot : LinearMap.range A.mulVecLin ⊓ F 1 = ⊥)
    (htop : LinearMap.ker A.mulVecLin ⊔ F 1 = ⊤)
    (hmid : let L := (LinearMap.ker A.mulVecLin ⊓ F 1).map B.mulVecLin
            IsCompl L (conjSub L)) :
    ∃ M : MHS n, M.W = weight A.mulVecLin ∧ M.F = F ∧
      ∀ i, (M.W i).map A.mulVecLin ≤ M.W (i - 1) := by
  have hAA (x : n → ℂ) : A.mulVecLin (A.mulVecLin x) = 0 := by
    rw [← Module.End.mul_apply, ← pow_two, hsq, LinearMap.zero_apply]
  have hRK : LinearMap.range A.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    exact hAA x
  have cR := ha.definedOver_range.conjSub_eq
  have cK := ha.definedOver_ker.conjSub_eq
  have w0 : weight A.mulVecLin 0 = LinearMap.range A.mulVecLin := by simp [weight]
  have w1 : weight A.mulVecLin 1 = LinearMap.ker A.mulVecLin := by simp [weight]
  have mono : Monotone (weight A.mulVecLin) := by
    intro i j hij
    unfold weight
    split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | exact hRK | omega
  have hc : IsCompl ((LinearMap.ker A.mulVecLin ⊓ F 1).map B.mulVecLin)
      ((LinearMap.ker A.mulVecLin ⊓ conjSub (F 1)).map B.mulVecLin) := by
    have h : IsCompl _ (conjSub _) := hmid
    rwa [hb.conjSub_map, map_inf, cK] at h
  obtain ⟨d, s⟩ := grade_compl_of_map B.mulVecLin hk inf_le_left inf_le_left hc
  refine ⟨{ W := weight A.mulVecLin, F := F, defined_W := fun w => ?_, opposed := ?_ },
    rfl, rfl, fun i => ?_⟩
  · unfold weight
    split_ifs
    exacts [definedOver_sub_bot, ha.definedOver_range, ha.definedOver_ker, definedOver_sub_top]
  · refine isOpposed_of_three_grades mono (by simp [weight]) (by simp [weight]) hf h2 h0
      (fun _ _ h => conjSub.monotone (hf h)) (by rw [h2, map_bot]) (by rw [h0, map_top])
      ?_ ?_ ?_ ?_ (by rwa [w0, w1]) (by rwa [w0, w1])
    · rw [w0]
      exact disjoint_iff.mpr hbot
    · rw [w0, disjoint_iff, ← cR, ← map_inf, hbot, map_bot]
    · rwa [w1]
    · rw [w1, ← cK, ← map_sup, htop, map_top]
  · show (weight A.mulVecLin i).map A.mulVecLin ≤ weight A.mulVecLin (i - 1)
    rcases le_or_gt i 0 with hi | hi
    · refine (Submodule.map_mono ((mono hi).trans w0.le)).trans ?_
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [hAA x]
      exact zero_mem _
    · refine (Submodule.map_mono le_top).trans ?_
      rw [Submodule.map_top, ← w0]
      exact mono (by omega)

end SectionConjecture.LogBound.PlaneAnchor.LimitWeight
