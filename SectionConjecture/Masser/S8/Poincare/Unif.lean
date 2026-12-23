import SectionConjecture.Masser.S8.Poincare.HeightMap
import SectionConjecture.Masser.S8.Poincare.Restrict
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# S8b (iv). Uniformization of an abelian subvariety

Let `U` uniformize `E` and let `B ⊆ E` be a divisible subgroup with closed image. Then `B` is
uniformized by the restriction of `U` to a complex subspace `W ⊆ ℂ^g`:

* `Γ = exp⁻¹(B)` is closed and cut out by the analytic equations `p(θ(z)) = 0`, `p` a form
  vanishing on `B` (`mem_preB_iff`);
* `W = {w | ℂ w ⊆ Γ}` is a complex subspace, and `ℝ v ⊆ Γ` implies `v ∈ W` by the identity
  theorem (`mem_W_of_real`);
* for a complement `W'`, `Γ ∩ W'` is uniformly discrete (`exists_sep`, the argument for
  closed subgroups of `ℝ^n`);
* modulo `W` and the lattice, `Γ` is covered by the finite set of small points of
  `Γ ∩ W'`; so `exp W` has finite index in `B`, hence equals `B` by divisibility
  (`exp_W_eq`), and `W ∩ Λ` is cocompact in `W`;
* `θ ∘ L` for a linear isomorphism `L : ℂ^{g'} ≅ W` inherits the growth bounds.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial Filter Topology Metric

namespace SectionConjecture.Masser.S8b

noncomputable section

open SectionConjecture.Masser.S8a

variable {σ : Type} [Fintype σ]

/-! ## Forms and the Zariski topology -/

omit [Fintype σ] in
/-- A point of an open set is separated from the complement by a form. -/
theorem exists_form_of_isOpen {s : Set (PS σ)} (hs : IsOpen s) {x : PS σ} (hx : x ∈ s) :
    ∃ (p : MvPolynomial σ ℂ) (n : ℕ), p.IsHomogeneous n ∧ eval x.rep p ≠ 0 ∧
      ∀ y : PS σ, eval y.rep p ≠ 0 → y ∈ s := by
  change TopologicalSpace.GenerateOpen _ s at hs
  induction hs generalizing x with
  | basic s hs =>
    obtain ⟨p, n, hp, rfl⟩ := hs
    exact ⟨p, n, hp, hx, fun y hy => hy⟩
  | univ => exact ⟨1, 0, isHomogeneous_one _ _, by simp, fun y _ => trivial⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨p, m, hp, hpx, hps⟩ := ihs hx.1
    obtain ⟨q, n, hq, hqx, hqt⟩ := iht hx.2
    refine ⟨p * q, m + n, hp.mul hq, by rw [map_mul]; exact mul_ne_zero hpx hqx,
      fun y hy => ?_⟩
    rw [map_mul] at hy
    exact ⟨hps y (left_ne_zero_of_mul hy), hqt y (right_ne_zero_of_mul hy)⟩
  | sUnion S _ ih =>
    obtain ⟨t, ht, hxt⟩ := Set.mem_sUnion.mp hx
    obtain ⟨p, n, hp, hpx, hpt⟩ := ih t ht hxt
    exact ⟨p, n, hp, hpx, fun y hy => Set.mem_sUnion.mpr ⟨t, ht, hpt y hy⟩⟩

omit [Fintype σ] in
theorem eval_rep_eq_zero_iff {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n)
    {v : σ → ℂ} (hv : v ≠ 0) : eval (PS.mk v hv).rep p = 0 ↔ eval v p = 0 := by
  obtain ⟨a, ha⟩ := PS.exists_rep_eq_smul (x := PS.mk v hv) rfl
  rw [ha, Units.smul_def, Masser.Hilbert.eval_smul_of_isHomogeneous hp, mul_eq_zero]
  simp [a.ne_zero]

omit [Fintype σ] in
theorem differentiable_eval {F : ℂ → σ → ℂ} (hF : ∀ i, Differentiable ℂ fun c => F c i)
    (p : MvPolynomial σ ℂ) : Differentiable ℂ fun c => eval (F c) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact fun x => (hp x).add (hq x)
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact fun x => (hp x).mul (hF i x)

/-! ## The preimage of `B` -/

section Preimage

variable {E : ProjGroup σ} (U : Uniformization E) (B : AddSubgroup E.G)

/-- The preimage `Γ = exp⁻¹(B)`. -/
def preB : AddSubgroup (Fin U.g → ℂ) := B.comap U.exp

theorem mem_preB {z : Fin U.g → ℂ} : z ∈ preB U B ↔ U.exp z ∈ B := Iff.rfl

theorem continuous_θ : Continuous U.θ := continuous_pi fun i => (U.entire i).continuous

variable {B}

theorem mem_preB_iff (hc : IsClosed (E.ι '' B)) {z : Fin U.g → ℂ} :
    z ∈ preB U B ↔ ∀ (p : MvPolynomial σ ℂ) (n : ℕ), p.IsHomogeneous n →
      (∀ b ∈ B, eval (E.ι b).rep p = 0) → eval (U.θ z) p = 0 := by
  constructor
  · intro hz p n hp hvan
    have h := hvan _ hz
    rw [← U.coords z, eval_rep_eq_zero_iff hp] at h
    exact h
  · intro h
    by_contra hz
    have hx : E.ι (U.exp z) ∈ (E.ι '' B)ᶜ := by
      rintro ⟨b, hb, he⟩
      exact hz (by rw [mem_preB, ← E.injective he]; exact hb)
    obtain ⟨p, n, hp, hpx, hps⟩ := exists_form_of_isOpen hc.isOpen_compl hx
    refine hpx ?_
    rw [← U.coords z, eval_rep_eq_zero_iff hp]
    refine h p n hp fun b hb => ?_
    by_contra hne
    exact hps _ hne ⟨b, hb, rfl⟩

theorem isClosed_preB (hc : IsClosed (E.ι '' B)) : IsClosed (preB U B : Set (Fin U.g → ℂ)) := by
  have : (preB U B : Set (Fin U.g → ℂ)) = ⋂ (p : MvPolynomial σ ℂ) (n : ℕ)
      (_ : p.IsHomogeneous n) (_ : ∀ b ∈ B, eval (E.ι b).rep p = 0),
      {z | eval (U.θ z) p = 0} := by
    ext z
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_preB_iff U hc
  rw [this]
  refine isClosed_iInter fun p => isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  exact (MvPolynomial.continuous_eval (p := p)).comp (continuous_θ U)

theorem ker_le_preB : U.exp.ker ≤ preB U B := fun z hz => by
  change U.exp z ∈ B
  rw [AddMonoidHom.mem_ker.mp hz]
  exact zero_mem B

/-! ## The subspace `W` -/

variable (B) in
/-- The largest complex subspace contained in `Γ`. -/
def W : Submodule ℂ (Fin U.g → ℂ) where
  carrier := {w | ∀ c : ℂ, c • w ∈ preB U B}
  add_mem' := fun ha hb c => by
    rw [smul_add]
    exact add_mem (ha c) (hb c)
  zero_mem' := fun c => by
    rw [smul_zero]
    exact zero_mem _
  smul_mem' := fun a w hw c => by
    rw [smul_smul]
    exact hw _

theorem W_le {w : Fin U.g → ℂ} (hw : w ∈ W U B) : w ∈ preB U B := by
  simpa using hw 1

/-- Identity theorem: a real line in `Γ` gives a complex line. -/
theorem mem_W_of_real (hc : IsClosed (E.ι '' B)) {v : Fin U.g → ℂ}
    (hv : ∀ t : ℝ, (t : ℂ) • v ∈ preB U B) : v ∈ W U B := by
  intro c
  rw [mem_preB_iff U hc]
  intro p n hp hvan
  let g : ℂ → ℂ := fun c => eval (U.θ (c • v)) p
  have hg : Differentiable ℂ g := differentiable_eval (fun i =>
    (U.entire i).comp ((differentiable_id.smul_const v))) p
  have hgR : ∀ t : ℝ, g t = 0 := fun t => (mem_preB_iff U hc).mp (hv t) p n hp hvan
  have hfreq : ∃ᶠ c in 𝓝[≠] (0 : ℂ), g c = 0 := by
    have ht : Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [Complex.ofReal_zero] at this
        exact this
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Frequently.of_forall fun k => hgR _)
  have h0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun z _ => hg.analyticAt z) isPreconnected_univ (Set.mem_univ 0) hfreq
  exact h0 (Set.mem_univ c)

/-! ## Discreteness transversal to `W` -/

theorem exists_sep (hc : IsClosed (E.ι '' B)) {W' : Submodule ℂ (Fin U.g → ℂ)}
    (hW : IsCompl (W U B) W') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d ∈ preB U B, d ∈ W' → d ≠ 0 → δ ≤ ‖d‖ := by
  by_contra h
  push Not at h
  choose d hdB hdW hd0 hdlt using fun k : ℕ => h (1 / ((k : ℝ) + 1)) (by positivity)
  have hr : ∀ k, 0 < ‖d k‖ := fun k => norm_pos_iff.mpr (hd0 k)
  let u : ℕ → Fin U.g → ℂ := fun k => ((‖d k‖⁻¹ : ℝ) : ℂ) • d k
  have hu1 : ∀ k, ‖u k‖ = 1 := fun k => by
    simp only [u, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ (hr k).ne'
  have hduk : ∀ k, d k = ((‖d k‖ : ℝ) : ℂ) • u k := fun k => by
    simp only [u, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (hr k).ne',
      Complex.ofReal_one, one_smul]
  have hK : IsCompact (sphere (0 : Fin U.g → ℂ) 1 ∩ W') :=
    (isCompact_sphere 0 1).inter_right W'.closed_of_finiteDimensional
  obtain ⟨a, ⟨ha1, haW⟩, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := u) fun k =>
    ⟨by rw [mem_sphere_zero_iff_norm]; exact hu1 k, W'.smul_mem _ (hdW k)⟩
  have hreal : ∀ t : ℝ, (t : ℂ) • a ∈ preB U B := by
    intro t
    let y : ℕ → Fin U.g → ℂ := fun j => (⌊t / ‖d (φ j)‖⌋ : ℤ) • d (φ j)
    have hy : ∀ j, y j ∈ preB U B := fun j => zsmul_mem (hdB _) _
    refine (isClosed_preB U hc).mem_of_tendsto (b := atTop) (f := y) ?_ (Eventually.of_forall hy)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ j, ‖y j - (t : ℂ) • a‖ ≤ ‖d (φ j)‖ + |t| * ‖u (φ j) - a‖ := by
      intro j
      set r := ‖d (φ j)‖ with hrdef
      have hr0 : 0 < r := hr _
      have e : y j - (t : ℂ) • a = (((⌊t / r⌋ : ℝ) * r - t : ℝ) : ℂ) • u (φ j) +
          (t : ℂ) • (u (φ j) - a) := by
        have hyj : y j = (((⌊t / r⌋ : ℝ) * r : ℝ) : ℂ) • u (φ j) := by
          change (⌊t / r⌋ : ℤ) • d (φ j) = _
          rw [hduk (φ j), ← hrdef, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
          congr 1
          norm_cast
        rw [hyj]
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, hu1, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have h1 := Int.floor_le (t / r)
        have h2 := Int.lt_floor_add_one (t / r)
        rw [abs_le]
        constructor
        · have : (t / r - 1) * r ≤ (⌊t / r⌋ : ℝ) * r :=
            mul_le_mul_of_nonneg_right (by linarith) hr0.le
          rw [sub_mul, div_mul_cancel₀ _ hr0.ne'] at this
          linarith
        · have : (⌊t / r⌋ : ℝ) * r ≤ t / r * r := mul_le_mul_of_nonneg_right h1 hr0.le
          rw [div_mul_cancel₀ _ hr0.ne'] at this
          linarith
      · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine squeeze_zero (fun j => norm_nonneg _) hb ?_
    have h1 : Tendsto (fun j => ‖d (φ j)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun j => norm_nonneg _) (fun j => (hdlt (φ j)).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have h2 : Tendsto (fun j => ‖u (φ j) - a‖) atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
    simpa using h1.add (h2.const_mul |t|)
  have haW' : a ∈ W U B := mem_W_of_real U hc hreal
  have : a = 0 := (Submodule.disjoint_def.mp hW.disjoint) a haW' haW
  rw [mem_sphere_zero_iff_norm, this, norm_zero] at ha1
  exact zero_ne_one ha1

omit [Fintype σ] in
/-- A uniformly discrete bounded set in `ℂ^g` is finite. -/
theorem finite_of_sep {n : ℕ} {S : Set (Fin n → ℂ)} {δ R : ℝ} (hδ : 0 < δ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ ‖x - y‖) (hR : S ⊆ closedBall 0 R) : S.Finite := by
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall
    (0 : Fin n → ℂ) R) (half_pos hδ)
  have hc : ∀ x ∈ S, ∃ c ∈ t, x ∈ ball c (δ / 2) := fun x hx => by
    simpa using hcov (hR hx)
  choose! c hct hcb using hc
  refine Set.Finite.of_finite_image (f := c) (htf.subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact hct x hx
  · intro x hx y hy hxy
    by_contra hne
    have h1 := hcb x hx
    have h2 := hcb y hy
    rw [hxy] at h1
    rw [mem_ball, dist_eq_norm] at h1 h2
    have := hS x hx y hy hne
    have h3 : ‖x - y‖ ≤ ‖x - c y‖ + ‖y - c y‖ := by
      calc ‖x - y‖ = ‖(x - c y) - (y - c y)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith

end Preimage

/-! ## The uniformization of `B` -/

section Main

variable {E : ProjGroup σ} (U : Uniformization E) {B : AddSubgroup E.G}

/-- `exp W` as a subgroup of `E.G`. -/
def expW : AddSubgroup E.G := (W U B).toAddSubgroup.map U.exp

theorem expW_le : expW U (B := B) ≤ B := by
  rintro _ ⟨w, hw, rfl⟩
  exact W_le U hw

/-- The small transversal points. -/
def smallSet (W' : Submodule ℂ (Fin U.g → ℂ)) (R : ℝ) : Set (Fin U.g → ℂ) :=
  {d | d ∈ preB U B ∧ d ∈ W' ∧ ‖d‖ ≤ R}

theorem finite_smallSet (hc : IsClosed (E.ι '' B)) {W' : Submodule ℂ (Fin U.g → ℂ)}
    (hW : IsCompl (W U B) W') (R : ℝ) : (smallSet U (B := B) W' R).Finite := by
  obtain ⟨δ, hδ, hsep⟩ := exists_sep U hc hW
  refine finite_of_sep (R := R) hδ (fun x hx y hy hxy => ?_) fun x hx => ?_
  · exact hsep (x - y) (sub_mem hx.1 hy.1) (sub_mem hx.2.1 hy.2.1) (sub_ne_zero.mpr hxy)
  · rw [mem_closedBall, dist_zero_right]
    exact hx.2.2

/-- Every point of `Γ` is a point of `W` plus a small transversal point, modulo `Λ`. -/
theorem exists_decomp {W' : Submodule ℂ (Fin U.g → ℂ)} (hW : IsCompl (W U B) W') {c₀ : ℝ}
    (hc₀ : ∀ z, ∃ ω ∈ U.exp.ker, ‖z - ω‖ ≤ c₀) {γ : Fin U.g → ℂ} (hγ : γ ∈ preB U B) :
    ∃ w ∈ W U B, ∃ d ∈ smallSet U (B := B) W'
      (‖LinearMap.toContinuousLinearMap (W'.projection (W U B) hW.symm)‖ * c₀),
      U.exp γ = U.exp w + U.exp d := by
  obtain ⟨ω, hω, hle⟩ := hc₀ γ
  set P1 := (W U B).projection W' hW
  set P2 := W'.projection (W U B) hW.symm
  set r := γ - ω
  have hr : r ∈ preB U B := sub_mem hγ (ker_le_preB U hω)
  have hsum : P1 r + P2 r = r := Submodule.projection_add_projection_eq_self hW r
  have hw : P1 r ∈ W U B := Submodule.projection_apply_mem hW r
  refine ⟨P1 r, hw, P2 r, ⟨?_, Submodule.projection_apply_mem hW.symm r, ?_⟩, ?_⟩
  · have : P2 r = r - P1 r := eq_sub_of_add_eq' hsum
    rw [this]
    exact sub_mem hr (W_le U hw)
  · calc ‖P2 r‖ = ‖LinearMap.toContinuousLinearMap P2 r‖ := rfl
      _ ≤ ‖LinearMap.toContinuousLinearMap P2‖ * ‖r‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  · rw [← map_add, hsum]
    have : γ = ω + r := by simp [r]
    rw [this, map_add, AddMonoidHom.mem_ker.mp hω, zero_add]

/-- `exp W = B` for divisible `B`. -/
theorem expW_eq (hc : IsClosed (E.ι '' B))
    (hdiv : ∀ n : ℕ, 0 < n → ∀ b ∈ B, ∃ b' ∈ B, n • b' = b) : expW U (B := B) = B := by
  classical
  refine le_antisymm (expW_le U) fun b hb => ?_
  obtain ⟨c₀, hc₀⟩ := U.cocompact
  obtain ⟨W', hW⟩ := Submodule.exists_isCompl (W U B)
  set R := ‖LinearMap.toContinuousLinearMap (W'.projection (W U B) hW.symm)‖ * c₀
  have hfin := finite_smallSet U hc hW R
  set N := hfin.toFinset.card
  -- every multiple of an element of `B` is in some coset `exp d + exp W`
  have hcos : ∀ b ∈ B, ∃ d ∈ hfin.toFinset, b - U.exp d ∈ expW U (B := B) := by
    intro b hb
    obtain ⟨γ, rfl⟩ := U.surjective b
    obtain ⟨w, hw, d, hd, he⟩ := exists_decomp U hW hc₀ hb
    exact ⟨d, hfin.mem_toFinset.mpr hd, by rw [he, add_sub_cancel_right]; exact ⟨w, hw, rfl⟩⟩
  have hfact : ∀ b ∈ B, N.factorial • b ∈ expW U (B := B) := by
    intro b hb
    choose! dd hdd hdb using hcos
    let F : Fin (N + 1) → hfin.toFinset := fun j =>
      ⟨dd ((j : ℕ) • b), hdd _ (AddSubgroup.nsmul_mem B hb j)⟩
    obtain ⟨i, j, hij, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by simp [N])
    have he : dd ((i : ℕ) • b) = dd ((j : ℕ) • b) := congrArg Subtype.val hF
    have hi := hdb _ (AddSubgroup.nsmul_mem B hb i)
    have hj := hdb _ (AddSubgroup.nsmul_mem B hb j)
    rw [he] at hi
    have hsub := sub_mem hi hj
    rw [sub_sub_sub_cancel_right] at hsub
    -- `|i - j| • b ∈ exp W` with `1 ≤ |i - j| ≤ N`
    have key : ∀ m : ℕ, 1 ≤ m → m ≤ N → m • b ∈ expW U (B := B) →
        N.factorial • b ∈ expW U (B := B) := by
      intro m hm1 hmN hm
      obtain ⟨r, hr⟩ := Nat.dvd_factorial hm1 hmN
      rw [hr, mul_nsmul]
      exact AddSubgroup.nsmul_mem _ hm r
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · refine key ((j : ℕ) - i) (by omega) (by omega) ?_
      have : ((j : ℕ) - i) • b = -((i : ℕ) • b - (j : ℕ) • b) := by
        rw [neg_sub, sub_eq_add_neg, sub_nsmul _ h.le]
      rw [this]
      exact neg_mem hsub
    · refine key ((i : ℕ) - j) (by omega) (by omega) ?_
      rw [sub_nsmul _ h.le, ← sub_eq_add_neg]
      exact hsub
  obtain ⟨b', hb', rfl⟩ := hdiv N.factorial (Nat.factorial_pos N) b hb
  exact hfact b' hb'

/-- `W ∩ Λ` is cocompact in `W`. -/
theorem exists_cocompact (hc : IsClosed (E.ι '' B))
    (hdiv : ∀ n : ℕ, 0 < n → ∀ b ∈ B, ∃ b' ∈ B, n • b' = b) :
    ∃ c : ℝ, ∀ w ∈ W U B, ∃ ω ∈ W U B, U.exp ω = 0 ∧ ‖w - ω‖ ≤ c := by
  classical
  obtain ⟨c₀, hc₀⟩ := U.cocompact
  obtain ⟨W', hW⟩ := Submodule.exists_isCompl (W U B)
  set R := ‖LinearMap.toContinuousLinearMap (W'.projection (W U B) hW.symm)‖ * c₀
  have hfin := finite_smallSet U hc hW R
  have hW_eq := expW_eq U hc hdiv
  have hwd : ∀ d ∈ smallSet U (B := B) W' R, ∃ w ∈ W U B, U.exp w = U.exp d := by
    intro d hd
    have : U.exp d ∈ expW U (B := B) := by rw [hW_eq]; exact hd.1
    obtain ⟨w, hw, he⟩ := this
    exact ⟨w, hw, he⟩
  choose! wd hwdW hwde using hwd
  refine ⟨c₀ + ∑ d ∈ hfin.toFinset, ‖d - wd d‖, fun w hw => ?_⟩
  obtain ⟨ω, hω, hle⟩ := hc₀ w
  have hωB : ω ∈ preB U B := ker_le_preB U hω
  set P1 := (W U B).projection W' hW
  set P2 := W'.projection (W U B) hW.symm
  set r := ω - w
  have hr : r ∈ preB U B := sub_mem hωB (W_le U hw)
  have hsum : P1 r + P2 r = r := Submodule.projection_add_projection_eq_self hW r
  have hP1 : P1 r ∈ W U B := Submodule.projection_apply_mem hW r
  have hd : P2 r ∈ smallSet U (B := B) W' R := by
    refine ⟨?_, Submodule.projection_apply_mem hW.symm r, ?_⟩
    · have : P2 r = r - P1 r := eq_sub_of_add_eq' hsum
      rw [this]
      exact sub_mem hr (W_le U hP1)
    · calc ‖P2 r‖ = ‖LinearMap.toContinuousLinearMap P2 r‖ := rfl
        _ ≤ ‖LinearMap.toContinuousLinearMap P2‖ * ‖r‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ R := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [norm_sub_rev]
            exact hle
  refine ⟨w + P1 r + wd (P2 r), add_mem (add_mem hw hP1) (hwdW _ hd), ?_, ?_⟩
  · rw [map_add, hwde _ hd, ← map_add, add_assoc, hsum]
    simp only [r, add_sub_cancel]
    exact AddMonoidHom.mem_ker.mp hω
  · have e : w - (w + P1 r + wd (P2 r)) = (w - ω) + (P2 r - wd (P2 r)) := by
      have : ω = w + P1 r + P2 r := by rw [add_assoc, hsum]; simp [r]
      rw [this]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add hle ?_)
    exact Finset.single_le_sum (f := fun d => ‖d - wd d‖) (fun _ _ => norm_nonneg _)
      (hfin.mem_toFinset.mpr hd)

/-- **Uniformization of an abelian subvariety.** -/
theorem nonempty_uniformization_restrict (hU : Nonempty (Uniformization E))
    (hc : IsClosed (E.ι '' B)) (hi : IsIrreducible (E.ι '' B))
    (hdiv : ∀ n : ℕ, 0 < n → ∀ b ∈ B, ∃ b' ∈ B, n • b' = b) :
    Nonempty (Uniformization (E.restrict B hc hi)) := by
  classical
  obtain ⟨U⟩ := hU
  set g' := Module.finrank ℂ (W U B)
  let L : (Fin g' → ℂ) ≃ₗ[ℂ] W U B := LinearEquiv.ofFinrankEq _ _ (by simp [g'])
  let Lc : (Fin g' → ℂ) →L[ℂ] (Fin U.g → ℂ) :=
    LinearMap.toContinuousLinearMap ((W U B).subtype ∘ₗ L.toLinearMap)
  let Li : (W U B) →L[ℂ] (Fin g' → ℂ) := LinearMap.toContinuousLinearMap L.symm.toLinearMap
  have hLW : ∀ z, Lc z ∈ W U B := fun z => (L z).2
  have hLi : ∀ z, Li ⟨Lc z, hLW z⟩ = z := fun z => L.symm_apply_apply z
  have hLc_inj : Function.Injective Lc := fun z z' h => by
    have := congrArg Subtype.val (show L z = L z' from Subtype.ext h)
    exact L.injective (Subtype.ext this)
  let ex : (Fin g' → ℂ) →+ (E.restrict B hc hi).G :=
    { toFun := fun z => ⟨U.exp (Lc z), W_le U (hLW z)⟩
      map_zero' := Subtype.ext (show U.exp (Lc 0) = 0 by rw [map_zero, map_zero])
      map_add' := fun z z' => Subtype.ext (show U.exp (Lc (z + z')) = U.exp (Lc z) +
        U.exp (Lc z') by rw [map_add, map_add]) }
  have hW_eq := expW_eq U hc hdiv
  obtain ⟨c, hc'⟩ := U.growth
  have hc0 : 0 ≤ c := by
    obtain ⟨h1, h2⟩ := hc' 0
    have := h2.trans h1
    rw [Real.exp_le_exp] at this
    nlinarith [norm_nonneg (0 : Fin U.g → ℂ), sq_nonneg ‖(0 : Fin U.g → ℂ)‖]
  obtain ⟨c₁, hc₁⟩ := exists_cocompact U hc hdiv
  obtain ⟨ε, hε, hdisc⟩ := U.discrete
  set M := ‖Lc‖
  have hgrow : ∀ z : Fin g' → ℂ, c * (1 + ‖Lc z‖ ^ 2) ≤ c * (1 + M ^ 2) * (1 + ‖z‖ ^ 2) := by
    intro z
    have h1 : ‖Lc z‖ ≤ M * ‖z‖ := Lc.le_opNorm z
    have h2 : ‖Lc z‖ ^ 2 ≤ M ^ 2 * ‖z‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : 1 + ‖Lc z‖ ^ 2 ≤ (1 + M ^ 2) * (1 + ‖z‖ ^ 2) := by
      nlinarith [sq_nonneg M, sq_nonneg ‖z‖]
    calc c * (1 + ‖Lc z‖ ^ 2) ≤ c * ((1 + M ^ 2) * (1 + ‖z‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 hc0
      _ = _ := by ring
  refine ⟨{
    g := g'
    exp := ex
    surjective := ?_
    θ := fun z => U.θ (Lc z)
    entire := fun i => (U.entire i).comp Lc.differentiable
    ne_zero := fun z => U.ne_zero _
    coords := fun z => U.coords (Lc z)
    growth := ⟨c * (1 + M ^ 2), fun z => ⟨?_, ?_⟩⟩
    cocompact := ⟨‖Li‖ * c₁, fun z => ?_⟩
    discrete := ⟨ε / (M + 1), by positivity, fun ω hω hω0 => ?_⟩ }⟩
  · rintro ⟨b, hb⟩
    rw [← hW_eq] at hb
    obtain ⟨w, hw, rfl⟩ := hb
    refine ⟨L.symm ⟨w, hw⟩, Subtype.ext ?_⟩
    change U.exp (((L (L.symm ⟨w, hw⟩)) : W U B) : Fin U.g → ℂ) = U.exp w
    rw [L.apply_symm_apply]
  · exact (hc' (Lc z)).1.trans (Real.exp_le_exp.mpr (hgrow z))
  · refine le_trans (Real.exp_le_exp.mpr ?_) (hc' (Lc z)).2
    linarith [hgrow z]
  · obtain ⟨ω, hωW, hω0, hle⟩ := hc₁ (Lc z) (hLW z)
    refine ⟨Li ⟨ω, hωW⟩, ?_, ?_⟩
    · rw [AddMonoidHom.mem_ker]
      refine Subtype.ext ?_
      change U.exp (Lc (Li ⟨ω, hωW⟩)) = 0
      have : Lc (Li ⟨ω, hωW⟩) = ω := congrArg Subtype.val (L.apply_symm_apply ⟨ω, hωW⟩)
      rw [this, hω0]
    · have e : z - Li ⟨ω, hωW⟩ = Li ⟨Lc z - ω, sub_mem (hLW z) hωW⟩ := by
        conv_lhs => rw [← hLi z]
        rw [← map_sub]
        rfl
      rw [e]
      refine (Li.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact hle
  · have hker : U.exp (Lc ω) = 0 := by
      have := congrArg Subtype.val (AddMonoidHom.mem_ker.mp hω)
      exact this
    have hne : Lc ω ≠ 0 := fun h => hω0 (hLc_inj (h.trans (map_zero Lc).symm))
    have h1 := hdisc (Lc ω) (AddMonoidHom.mem_ker.mpr hker) hne
    have h2 : ‖Lc ω‖ ≤ M * ‖ω‖ := Lc.le_opNorm ω
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg ω, norm_nonneg Lc]

end Main

end

end SectionConjecture.Masser.S8b
