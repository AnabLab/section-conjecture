import SectionConjecture.LogBound.JointPlan.Centres.StepRetraction
import SectionConjecture.LogBound.RankTests.Cuts
import SectionConjecture.LogBound.RankTests.Jets

/-!
# The uncut flag of a restriction and its kernel term

Lemma 17.1 (`lem:table`); "Why do the ten rank tests use the same kernel term?" in
`blueprint/Proof-RankTable.md`. Let `V` present ambient vectors by parameters `(z, q)` with
`z` in the raw kernel, and let `G` be an injective chart onto `{V (z, q) | q ∈ S}`. For any
level `F`:

* the pullback of `F` along `G` has dimension `dim {z | V (z, 0) ∈ F}` plus the dimension of its
  parameter image (`finrank_comap_chart`). The first term is the same for all the restrictions
  with `z` free.
* With a projection `Π_Z` onto the kernel preserving `F` (from an adapted basis) and the lift
  `T m = (1 - Π_Z) V (0, m)`, the space `uncut F M = G⁻¹ (F + T M)` for a parameter space `M`
  with `F`-image `M ∩ ker e` satisfies
  - `uncut ∩ ker (e ∘ q) = G⁻¹ F` (`uncut_inf_ker`),
  - its parameter image is `M` (`uncut_map`),
  - `dim uncut = dim M + dim {z | V (z, 0) ∈ F}` (`finrank_uncut`).

  This is the flag before imposing the active jet equation `e`, with the jet image `e M`.
* `uncutTape` and `uncutJets`: the resulting tape with the `Jets` of `RankTests`.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open Matrix Module
open OAI.NumberTheory.Transcendence.PeriodBounds FlagInterpolation

section Uncut

variable {T L Q D : Type} [Fintype T] [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
  [Fintype D]

/-- The parameter vector `(z, q)` as a linear map. -/
def paramLin : (L → ℂ) × (Q → ℂ) →ₗ[ℂ] (L ⊕ Q → ℂ) :=
  (LinearEquiv.sumArrowLequivProdArrow L Q ℂ ℂ).symm.toLinearMap

omit [Fintype T] [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
theorem paramLin_apply (z : L → ℂ) (q : Q → ℂ) : paramLin (z, q) = paramVec z q := by
  funext j
  cases j <;> rfl

variable (V : Matrix T (L ⊕ Q) ℂ) (Lv : Matrix (L ⊕ Q) T ℂ)

/-- The kernel presentation `z ↦ V (z, 0)`. -/
def zPart : (L → ℂ) →ₗ[ℂ] (T → ℂ) :=
  V.mulVecLin ∘ₗ paramLin ∘ₗ LinearMap.inl ℂ (L → ℂ) (Q → ℂ)

/-- The `q` parameters of an ambient vector. -/
def qPart : (T → ℂ) →ₗ[ℂ] (Q → ℂ) :=
  LinearMap.funLeft ℂ ℂ Sum.inr ∘ₗ Lv.mulVecLin

/-- The `z` parameters of an ambient vector. -/
def lPart : (T → ℂ) →ₗ[ℂ] (L → ℂ) :=
  LinearMap.funLeft ℂ ℂ Sum.inl ∘ₗ Lv.mulVecLin

omit [Fintype T] [DecidableEq L] [DecidableEq Q] in
theorem zPart_apply (z : L → ℂ) : zPart V z = V *ᵥ paramVec z 0 := by
  simp [zPart, paramLin_apply]

variable {V Lv}

theorem Lv_V (hLv : Lv * V = 1) (z : L → ℂ) (q : Q → ℂ) :
    Lv *ᵥ (V *ᵥ paramVec z q) = paramVec z q := by
  rw [mulVec_mulVec, hLv, one_mulVec]

theorem qPart_V (hLv : Lv * V = 1) (z : L → ℂ) (q : Q → ℂ) :
    qPart Lv (V *ᵥ paramVec z q) = q := by
  funext j
  simp [qPart, Lv_V hLv]

theorem lPart_V (hLv : Lv * V = 1) (z : L → ℂ) (q : Q → ℂ) :
    lPart Lv (V *ᵥ paramVec z q) = z := by
  funext j
  simp [lPart, Lv_V hLv]

omit [Fintype T] [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
theorem paramVec_zero : paramVec (0 : L → ℂ) (0 : Q → ℂ) = 0 := by
  funext j
  cases j <;> rfl

variable (hLv : Lv * V = 1) {G : Matrix T D ℂ} (hG : Function.Injective G.mulVec)
  {S : Submodule ℂ (Q → ℂ)}
  (hrange : ∀ y, (∃ x, G *ᵥ x = y) ↔ ∃ z, ∃ q ∈ S, y = V *ᵥ paramVec z q)

/-- The parameters read on the chart. -/
abbrev chartParams (Lv : Matrix (L ⊕ Q) T ℂ) (G : Matrix T D ℂ) : (D → ℂ) →ₗ[ℂ] (Q → ℂ) :=
  qPart Lv ∘ₗ G.mulVecLin

include hLv hG hrange in
/-- **Kernel term.** If `U` agrees with the pullback of `F` on the vectors with zero
parameters, then `dim U` is the dimension of its parameter image plus the kernel term. -/
theorem finrank_of_kernel {F : Submodule ℂ (T → ℂ)} {U : Submodule ℂ (D → ℂ)}
    (hle : ∀ x, G *ᵥ x ∈ F → qPart Lv (G *ᵥ x) = 0 → x ∈ U)
    (hker : ∀ x ∈ U, qPart Lv (G *ᵥ x) = 0 → G *ᵥ x ∈ F) :
    finrank ℂ U = finrank ℂ (U.map (chartParams Lv G)) + finrank ℂ (F.comap (zPart V)) := by
  have hl := RankTests.rank_loss U (chartParams Lv G)
  -- The vectors of `U` with zero parameters are the kernel vectors in `F`.
  let ψ : ↥(U ⊓ LinearMap.ker (chartParams Lv G)) →ₗ[ℂ] (L → ℂ) :=
    (lPart Lv ∘ₗ G.mulVecLin).domRestrict _
  have hpres (x : D → ℂ) (hx : qPart Lv (G *ᵥ x) = 0) :
      G *ᵥ x = V *ᵥ paramVec (lPart Lv (G *ᵥ x)) 0 := by
    obtain ⟨z, q, -, hzq⟩ := (hrange _).1 ⟨x, rfl⟩
    rw [hzq] at hx ⊢
    rw [qPart_V hLv] at hx
    rw [hx, lPart_V hLv]
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ⟨x, hxU, hx0⟩ h
    have h' : lPart Lv (G *ᵥ x) = 0 := h
    have hx0' : qPart Lv (G *ᵥ x) = 0 := LinearMap.mem_ker.1 hx0
    have : G *ᵥ x = G *ᵥ 0 := by
      rw [hpres x hx0', h', paramVec_zero, mulVec_zero, mulVec_zero]
    exact Subtype.ext (hG this)
  have hrangeψ : LinearMap.range ψ = F.comap (zPart V) := by
    ext z
    constructor
    · rintro ⟨⟨x, hxU, hx0⟩, rfl⟩
      have hx0' : qPart Lv (G *ᵥ x) = 0 := LinearMap.mem_ker.1 hx0
      change zPart V (lPart Lv (G *ᵥ x)) ∈ F
      rw [zPart_apply, ← hpres x hx0']
      exact hker x hxU hx0'
    · intro hz
      change zPart V z ∈ F at hz
      rw [zPart_apply] at hz
      obtain ⟨x, hx⟩ := (hrange _).2 ⟨z, 0, S.zero_mem, rfl⟩
      have hq : qPart Lv (G *ᵥ x) = 0 := by rw [hx, qPart_V hLv]
      refine ⟨⟨x, hle x (hx ▸ hz) hq, LinearMap.mem_ker.2 hq⟩, ?_⟩
      change lPart Lv (G *ᵥ x) = z
      rw [hx, lPart_V hLv]
  have hd : finrank ℂ ↥(U ⊓ LinearMap.ker (chartParams Lv G)) =
      finrank ℂ (F.comap (zPart V)) := by
    rw [← hrangeψ, LinearMap.finrank_range_of_inj hψ]
  omega

include hLv hG hrange in
/-- The dimension of the pullback of a level is the kernel term plus the dimension of its
parameter image. -/
theorem finrank_comap_chart (F : Submodule ℂ (T → ℂ)) :
    finrank ℂ (F.comap G.mulVecLin) =
      finrank ℂ ((F.comap G.mulVecLin).map (chartParams Lv G)) +
        finrank ℂ (F.comap (zPart V)) :=
  finrank_of_kernel hLv hG hrange (fun _ hx _ => hx) (fun _ hx _ => hx)

include hLv hrange in
/-- The parameter image of the pullback: the parameters in `S` with some presented vector in
`F`. -/
theorem mem_map_comap_chart (F : Submodule ℂ (T → ℂ)) (q : Q → ℂ) :
    q ∈ (F.comap G.mulVecLin).map (chartParams Lv G) ↔ q ∈ S ∧ ∃ z, V *ᵥ paramVec z q ∈ F := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, q', hq', hzq⟩ := (hrange _).1 ⟨x, rfl⟩
    change G *ᵥ x ∈ F at hx
    refine ⟨?_, z, ?_⟩
    · change qPart Lv (G *ᵥ x) ∈ S
      rw [hzq, qPart_V hLv]
      exact hq'
    · change V *ᵥ paramVec z (qPart Lv (G *ᵥ x)) ∈ F
      rw [hzq, qPart_V hLv, ← hzq]
      exact hx
  · rintro ⟨hq, z, hz⟩
    obtain ⟨x, hx⟩ := (hrange _).2 ⟨z, q, hq, rfl⟩
    refine ⟨x, ?_, ?_⟩
    · change G *ᵥ x ∈ F
      rw [hx]
      exact hz
    · change qPart Lv (G *ᵥ x) = q
      rw [hx, qPart_V hLv]

section Lift

variable [DecidableEq T]

variable (V) in
/-- The lift `m ↦ (1 - Π_Z) V (0, m)` of the parameters. -/
def liftLin (PZ : Matrix T T ℂ) : (Q → ℂ) →ₗ[ℂ] (T → ℂ) :=
  (1 - PZ).mulVecLin ∘ₗ V.mulVecLin ∘ₗ paramLin ∘ₗ LinearMap.inr ℂ (L → ℂ) (Q → ℂ)

omit [DecidableEq L] [DecidableEq Q] in
theorem liftLin_apply (PZ : Matrix T T ℂ) (m : Q → ℂ) :
    liftLin V PZ m = (1 - PZ) *ᵥ (V *ᵥ paramVec 0 m) := by
  change (1 - PZ) *ᵥ (V *ᵥ paramLin ((0 : L → ℂ), m)) = _
  rw [paramLin_apply]

variable (V G) in
/-- The level before imposing the active jet equation: the pullback of `F + T M`. -/
def uncut (PZ : Matrix T T ℂ) (F : Submodule ℂ (T → ℂ)) (M : Submodule ℂ (Q → ℂ)) :
    Submodule ℂ (D → ℂ) :=
  (F ⊔ M.map (liftLin V PZ)).comap G.mulVecLin

variable {PZ : Matrix T T ℂ} {F : Submodule ℂ (T → ℂ)}
  (hPF : ∀ y ∈ F, PZ *ᵥ y ∈ F)
  (hPfix : ∀ z, PZ *ᵥ (V *ᵥ paramVec z 0) = V *ᵥ paramVec z 0)
  (hPrange : ∀ y, ∃ z, PZ *ᵥ y = V *ᵥ paramVec z 0)

omit [DecidableEq L] [DecidableEq Q] in
include hPrange in
/-- The lift is presented, with parameters `m`. -/
theorem liftLin_presented (m : Q → ℂ) : ∃ z, liftLin V PZ m = V *ᵥ paramVec z m := by
  obtain ⟨z, hz⟩ := hPrange (V *ᵥ paramVec 0 m)
  refine ⟨-z, ?_⟩
  rw [liftLin_apply, sub_mulVec, one_mulVec, hz, ← mulVec_sub]
  congr 1
  funext j
  cases j <;> simp

include hLv hPrange in
theorem qPart_liftLin (m : Q → ℂ) : qPart Lv (liftLin V PZ m) = m := by
  obtain ⟨z, hz⟩ := liftLin_presented hPrange m
  rw [hz, qPart_V hLv]

omit [DecidableEq L] [DecidableEq Q] in
include hPF hPfix in
/-- The lift of a parameter of `F` lies in `F`. -/
theorem liftLin_mem {m : Q → ℂ} {z : L → ℂ} (hz : V *ᵥ paramVec z m ∈ F) :
    liftLin V PZ m ∈ F := by
  have h : liftLin V PZ m = V *ᵥ paramVec z m - PZ *ᵥ (V *ᵥ paramVec z m) := by
    have hs : paramVec z m = paramVec 0 m + paramVec z 0 := by
      funext j
      cases j <;> simp
    rw [liftLin_apply, sub_mulVec, one_mulVec, hs, mulVec_add, mulVec_add, hPfix]
    abel
  rw [h]
  exact F.sub_mem hz (hPF _ hz)

variable {M : Submodule ℂ (Q → ℂ)} (hMS : M ≤ S) {W : Type} [AddCommGroup W] [Module ℂ W]
  {e : (Q → ℂ) →ₗ[ℂ] W}
  (hA : ∀ q, (q ∈ S ∧ ∃ z, V *ᵥ paramVec z q ∈ F) ↔ (q ∈ M ∧ e q = 0))

omit [DecidableEq L] [DecidableEq Q] in
include hrange hPrange hMS in
theorem liftLin_chart {m : Q → ℂ} (hm : m ∈ M) : ∃ x, G *ᵥ x = liftLin V PZ m := by
  obtain ⟨z, hz⟩ := liftLin_presented hPrange m
  exact (hrange _).2 ⟨z, m, hMS hm, hz⟩

omit [DecidableEq T] in
include hLv hrange hA in
/-- The parameters of a chart vector in `F`. -/
theorem params_of_mem {x : D → ℂ} (hx : G *ᵥ x ∈ F) :
    qPart Lv (G *ᵥ x) ∈ M ∧ e (qPart Lv (G *ᵥ x)) = 0 := by
  obtain ⟨z, q, hq, hzq⟩ := (hrange _).1 ⟨x, rfl⟩
  rw [hzq, qPart_V hLv]
  exact (hA q).1 ⟨hq, z, hzq ▸ hx⟩

omit [DecidableEq L] [DecidableEq Q] in
include hrange hPrange hMS in
/-- Decompose a vector of the uncut level. -/
theorem uncut_decomp {x : D → ℂ} (hx : x ∈ uncut V G PZ F M) :
    ∃ y, G *ᵥ y ∈ F ∧ ∃ m ∈ M, G *ᵥ x = G *ᵥ y + liftLin V PZ m := by
  obtain ⟨f, hf, l, ⟨m, hm, rfl⟩, hfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨y', hy'⟩ := liftLin_chart hrange hPrange hMS hm
  obtain ⟨y, hy⟩ := (hrange f).2 (by
    obtain ⟨z₁, q₁, hq₁, h₁⟩ := (hrange _).1 ⟨x, rfl⟩
    obtain ⟨z₂, hz₂⟩ := liftLin_presented hPrange m
    refine ⟨z₁ - z₂, q₁ - m, S.sub_mem hq₁ (hMS hm), ?_⟩
    have : f = G *ᵥ x - liftLin V PZ m := by
      have hfl' : f + liftLin V PZ m = G *ᵥ x := hfl
      rw [← hfl', add_sub_cancel_right]
    rw [this, h₁, hz₂, ← mulVec_sub]
    congr 1
    funext j
    cases j <;> simp)
  refine ⟨y, hy ▸ hf, m, hm, ?_⟩
  rw [hy]
  change G.mulVecLin x = f + liftLin V PZ m
  exact hfl.symm

include hLv hrange hPF hPfix hPrange hMS hA in
/-- **The jet equation cuts the uncut level down to the pullback.** -/
theorem uncut_inf_ker :
    uncut V G PZ F M ⊓ LinearMap.ker (e ∘ₗ chartParams Lv G) = F.comap G.mulVecLin := by
  ext x
  constructor
  · rintro ⟨hx, hk⟩
    obtain ⟨y, hy, m, hm, hxy⟩ := uncut_decomp hrange hPrange hMS hx
    have hk' : e (qPart Lv (G *ᵥ x)) = 0 := LinearMap.mem_ker.1 hk
    have hey := (params_of_mem hLv hrange hA hy).2
    have hem : e m = 0 := by
      rw [hxy, map_add, qPart_liftLin hLv hPrange, map_add, hey, zero_add] at hk'
      exact hk'
    obtain ⟨-, z, hz⟩ := (hA m).2 ⟨hm, hem⟩
    change G *ᵥ x ∈ F
    rw [hxy]
    exact F.add_mem hy (liftLin_mem hPF hPfix hz)
  · intro hx
    refine ⟨Submodule.mem_comap.2 (Submodule.mem_sup_left hx), LinearMap.mem_ker.2 ?_⟩
    exact (params_of_mem hLv hrange hA hx).2

include hLv hrange hPrange hMS hA in
/-- The parameter image of the uncut level is `M`. -/
theorem uncut_map : (uncut V G PZ F M).map (chartParams Lv G) = M := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, m, hm, hxy⟩ := uncut_decomp hrange hPrange hMS hx
    change qPart Lv (G *ᵥ x) ∈ M
    rw [hxy, map_add, qPart_liftLin hLv hPrange]
    exact M.add_mem (params_of_mem hLv hrange hA hy).1 hm
  · intro hq
    obtain ⟨x, hx⟩ := liftLin_chart hrange hPrange hMS hq
    refine ⟨x, ?_, ?_⟩
    · change G.mulVecLin x ∈ F ⊔ M.map (liftLin V PZ)
      exact Submodule.mem_sup_right ⟨q, hq, hx.symm⟩
    · change qPart Lv (G *ᵥ x) = q
      rw [hx, qPart_liftLin hLv hPrange]

include hLv hG hrange hPF hPfix hPrange hMS hA in
/-- The uncut level has dimension `dim M` plus the kernel term. -/
theorem finrank_uncut :
    finrank ℂ (uncut V G PZ F M) = finrank ℂ M + finrank ℂ (F.comap (zPart V)) := by
  have h := finrank_of_kernel (U := uncut V G PZ F M) hLv hG hrange
    (fun x hx _ => Submodule.mem_comap.2 (Submodule.mem_sup_left hx)) (fun x hx h0 => by
      obtain ⟨y, hy, m, hm, hxy⟩ := uncut_decomp hrange hPrange hMS hx
      have hmy : m = -qPart Lv (G *ᵥ y) := by
        rw [hxy, map_add, qPart_liftLin hLv hPrange] at h0
        exact eq_neg_of_add_eq_zero_right h0
      have hp := params_of_mem hLv hrange hA hy
      obtain ⟨-, z, hz⟩ := (hA m).2 ⟨hm, by rw [hmy, map_neg, hp.2, neg_zero]⟩
      rw [hxy]
      exact F.add_mem hy (liftLin_mem hPF hPfix hz))
  rwa [uncut_map hLv hrange hPrange hMS hA] at h

include hLv hrange hPrange hMS hA in
/-- The jet image of the uncut level. -/
theorem uncut_map_effect :
    (uncut V G PZ F M).map (e ∘ₗ chartParams Lv G) = M.map e := by
  rw [Submodule.map_comp, uncut_map hLv hrange hPrange hMS hA]

end Lift

section Tape

variable {R : ℕ}

variable (G) in
/-- The uncut levels at the jet steps `1, …, R`, and the pullback of `F` elsewhere. -/
def uncutTape (F : Tape ℂ T) (U : Fin R → Submodule ℂ (D → ℂ)) : Tape ℂ D :=
  fun t => if h : 0 < t ∧ t ≤ R then U ⟨(t - 1).toNat, by omega⟩ else (F t).comap G.mulVecLin

omit [Fintype T] [DecidableEq L] [DecidableEq Q] in
theorem uncutTape_step (F : Tape ℂ T) (U : Fin R → Submodule ℂ (D → ℂ)) (j : Fin R) :
    uncutTape G F U (j.val + 1) = U j := by
  unfold uncutTape
  rw [dite_eq_left_of_eq_true (eq_true (by omega))]
  exact congrArg U (Fin.ext (by simp))

omit [Fintype T] [DecidableEq L] [DecidableEq Q] in
theorem uncutTape_off (F : Tape ℂ T) (U : Fin R → Submodule ℂ (D → ℂ)) {t : ℤ}
    (ht : t ≤ 0 ∨ (R : ℤ) < t) : uncutTape G F U t = (F t).comap G.mulVecLin := by
  unfold uncutTape
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]

variable (G) in
/-- The jet equations cut the uncut tape down to the pullback of `F`. -/
def uncutJets (F : Tape ℂ T) (U : Fin R → Submodule ℂ (D → ℂ)) (W : Fin R → Type)
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)] (eff : ∀ j, (D → ℂ) →ₗ[ℂ] W j)
    (hU : ∀ j, U j ⊓ LinearMap.ker (eff j) = (F (j.val + 1)).comap G.mulVecLin) :
    RankTests.Jets (uncutTape G F U) (pull G F) R where
  order j := { V := W j, effect := eff j }
  outside t ht := by rw [uncutTape_off F U ht]; rfl
  inside j := by
    rw [uncutTape_step]
    change _ = finrank ℂ ↥(U j ⊓ LinearMap.ker (eff j))
    rw [hU]
    rfl

omit [Fintype T] [DecidableEq L] [DecidableEq Q] in
/-- The uncut tape is a filtration when the uncut levels decrease, start inside the level `0`
and contain the pullbacks. -/
theorem uncutTape_fits (hG : Function.Injective G.mulVec) {F : Tape ℂ T}
    {U : Fin R → Submodule ℂ (D → ℂ)} {n : ℕ} (hF : Fits n F) (hR : R ≤ n)
    (h0 : ∀ j : Fin R, j.val = 0 → U j ≤ (F 0).comap G.mulVecLin)
    (hmono : ∀ j k : Fin R, k.val = j.val + 1 → U k ≤ U j)
    (hU : ∀ j : Fin R, (F (j.val + 1)).comap G.mulVecLin ≤ U j) :
    Fits n (uncutTape G F U) where
  anti := by
    refine antitone_int_of_succ_le fun t => ?_
    unfold uncutTape
    by_cases h1 : 0 < t + 1 ∧ t + 1 ≤ R
    · rw [dite_eq_left_of_eq_true (eq_true h1)]
      by_cases h2 : 0 < t ∧ t ≤ R
      · rw [dite_eq_left_of_eq_true (eq_true h2)]
        exact hmono _ _ (by simp only; omega)
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        have ht : t = 0 := by omega
        subst ht
        exact h0 _ (by simp)
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : 0 < t ∧ t ≤ R
      · rw [dite_eq_left_of_eq_true (eq_true h2)]
        refine le_trans (Submodule.comap_mono (hF.anti (by omega : t ≤ t + 1))) ?_
        have h := hU ⟨(t - 1).toNat, by omega⟩
        have ht : (((t - 1).toNat : ℕ) : ℤ) + 1 = t := by omega
        simp only [ht] at h
        exact h
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        exact Submodule.comap_mono (hF.anti (by omega))
  lo := by
    rw [uncutTape_off F U (Or.inl (by omega)), hF.lo, Submodule.comap_top]
  hi := by
    rw [uncutTape_off F U (Or.inr (by omega)), hF.hi]
    have hk : LinearMap.ker G.mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 (by exact hG)
    exact hk

end Tape

end Uncut

end
end SectionConjecture.LogBound.JointPlan.Centres
