import SectionConjecture.Masser.S8.Core.Geometry
import SectionConjecture.Masser.S8.Core.Vanishing
import SectionConjecture.Masser.S8.Core.Numerics
import SectionConjecture.Masser.S8.Core.Reduce
import SectionConjecture.Masser.S4.Box
import SectionConjecture.Masser.S5.Coordinates

/-!
# S8a. Masser's theorem for a simple abelian variety (Masser 1984, §4)

The proof of `masser_core`, with one copy of the variables (`t = 1`).

Let `P = exp u`. Stewart's trick (S4b) gives `b ≤ B` and a period `ω` with `v = b u - ω`
of size `≤ c_b / R`, so `θ(z v)` is bounded on `|z| ≤ R`, and `θ(s v)` represents
`s b P`. Lemma 11 (`exists_lf_kvec_ne_zero`, `lf_kvec_ne_zero`) gives a linear form `k`
nonvanishing at all `s b P`, S5b′ completes it to coordinates `ℓ`, and S7c gives the
zero estimate for `(k, ℓ)`. Siegel's lemma (Lemma 12) gives an integer polynomial `P₀`
vanishing at the points `y s = (s, ℓ(s b P)/k(s b P))`, `s ≤ S₀`. Extrapolation and
Liouville (Lemmas 14 and 15, `exists_vanishing`) extend the vanishing to `s ≤ S`. The
zero estimate then gives `s₀ ≥ 1` with `s₀ b P = 0`.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open MvPolynomial OAI.NumberTheory.Transcendence Arith Real

namespace SectionConjecture.Masser.S8a

noncomputable section

variable {σ : Type} [Fintype σ]

section Poly

variable {g L' : ℕ}

/-- The box polynomial with complex coefficients. -/
def cPoly (x : (Option (Fin g) → Fin (L' + 1)) → ℤ) : MvPolynomial (Option (Fin g)) ℂ :=
  ∑ j, monomial (mono j) ((x j : ℤ) : ℂ)

theorem eval_cPoly (x : (Option (Fin g) → Fin (L' + 1)) → ℤ) (y : Option (Fin g) → ℂ) :
    eval y (cPoly x) = ∑ j, (∏ k, y k ^ (j k : ℕ)) * x j := by
  rw [cPoly, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [mono_apply, mul_comm]

theorem cPoly_ne_zero {x : (Option (Fin g) → Fin (L' + 1)) → ℤ} (hx : x ≠ 0) :
    cPoly x ≠ 0 := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  intro h
  have hc : (cPoly x).coeff (mono j) = x j := by
    simp only [cPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      exact ite_eq_right_iff.mpr fun h => absurd (mono_injective h) hj'
    · simp
  rw [h] at hc
  exact hj (by simpa [eq_comm] using hc)

theorem totalDegree_cPoly_le (x : (Option (Fin g) → Fin (L' + 1)) → ℤ) :
    (cPoly x).totalDegree ≤ (g + 1) * L' := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  have := degree_mono_le (L' := L') j
  rw [Fintype.card_option, Fintype.card_fin] at this
  exact this

/-- The polynomial of the zero estimate: `X₀ P₀`. -/
def zPoly (x : (Option (Fin g) → Fin (L' + 1)) → ℤ) : MvPolynomial (Option (Fin g)) ℂ :=
  X none * cPoly x

theorem eval_zPoly (x : (Option (Fin g) → Fin (L' + 1)) → ℤ) (y : Option (Fin g) → ℂ) :
    eval y (zPoly x) = y none * ∑ j, (∏ k, y k ^ (j k : ℕ)) * x j := by
  rw [zPoly, eval_mul, eval_X, eval_cPoly]

theorem zPoly_ne_zero {x : (Option (Fin g) → Fin (L' + 1)) → ℤ} (hx : x ≠ 0) :
    zPoly x ≠ 0 :=
  mul_ne_zero (X_ne_zero _) (cPoly_ne_zero hx)

theorem totalDegree_zPoly_le (x : (Option (Fin g) → Fin (L' + 1)) → ℤ) :
    (zPoly x).totalDegree ≤ (g + 1) * L' + 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have := totalDegree_cPoly_le x
  omega

end Poly

theorem lf_mem {F : IntermediateField ℚ ℂ} (a : σ → ℤ) {w : σ → ℂ} (hw : ∀ i, w i ∈ F) :
    lf a w ∈ F :=
  sum_mem fun i _ => mul_mem (intCast_mem _ _) (hw i)

theorem differentiable_lf_theta {E : ProjGroup σ} (U : Uniformization E) (a : σ → ℤ)
    (v : Fin U.g → ℂ) : Differentiable ℂ fun z : ℂ => lf a (U.θ (z • v)) := by
  unfold lf
  exact Differentiable.fun_sum fun i _ =>
    (differentiable_const _).mul ((U.entire i).comp (differentiable_id.smul_const v))

/-- `masser_core` for `g ≥ 1`, `c₀ ≥ 0` and large `D`. -/
theorem masser_core_of_pos (E : ProjGroup σ) (hE : E.IsSimple) (hQ : E.IsDefinedOverQbar)
    (c₀ : ℝ) (hc₀ : 0 ≤ c₀) (U : Uniformization E) (hg : 1 ≤ U.g) :
    ∃ C : ℝ, 0 < C ∧ ∃ κ μ D₀ : ℕ, MasserCoreFrom E c₀ C κ μ D₀ := by
  classical
  -- the field of definition of the group law
  obtain ⟨K₀, hK₀fd, hK₀⟩ := exists_lawField E hQ
  have hd₀ : 1 ≤ Module.finrank ℚ K₀ := Module.finrank_pos
  -- Lemma 11: the denominator form `kk`, chosen at the origin
  let e : σ → ℕ := fun i => (Fintype.equivFin σ i : ℕ)
  have he : Function.Injective e := fun i j h => (Fintype.equivFin σ).injective (Fin.ext h)
  have heN : ∀ i, e i < Fintype.card σ := fun i => (Fintype.equivFin σ i).2
  obtain ⟨k₁, hk₁K, -, hk₁0⟩ :=
    exists_lf_kvec_ne_zero (nrep_ne_zero (E.ι 0)) he heN ⌈2 * exp c₀⌉₊
  have hk₁ : 2 * exp c₀ < k₁ := (Nat.le_ceil _).trans_lt (by exact_mod_cast hk₁K)
  have hk₁1 : 1 ≤ k₁ := by
    have : (0 : ℝ) < k₁ := lt_trans (by positivity) hk₁
    exact_mod_cast this
  set kk := kvec e k₁ with hkk
  have hlin0 : PS.lin kk (E.ι 0) ≠ 0 := (lin_ne_zero_iff _ _).mpr hk₁0
  -- the other coordinates (S5b′) and the zero estimate (S7c)
  obtain ⟨ℓ, hℓ⟩ := exists_independent_coords E hE.1 U kk ⟨0, hlin0⟩
  obtain ⟨C₇, hC₇, hZ⟩ := special_zero_estimate E hE U (Fin.cons kk ℓ) (by simpa using hℓ)
  have hN : 1 ≤ Fintype.card σ := Fintype.card_pos_iff.mpr ⟨idx (E.ι 0)⟩
  -- sizes of the coefficients of the linear forms
  set A : ℝ := (k₁ : ℝ) ^ Fintype.card σ + ∑ i, ∑ j, |(ℓ i j : ℝ)| + 1 with hAdef
  have hsum0 : 0 ≤ ∑ i, ∑ j, |(ℓ i j : ℝ)| := by positivity
  have hpow0 : (0 : ℝ) ≤ (k₁ : ℝ) ^ Fintype.card σ := by positivity
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hkA : ∀ i, |(kk i : ℝ)| ≤ A := fun i =>
    (abs_kvec_le e k₁ _ hk₁1 (fun i => (heN i).le) i).trans (by linarith)
  have hℓA : ∀ i j, |(ℓ i j : ℝ)| ≤ A := by
    intro i j
    have h1 : |(ℓ i j : ℝ)| ≤ ∑ j', |(ℓ i j' : ℝ)| :=
      Finset.single_le_sum (f := fun j' => |(ℓ i j' : ℝ)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h2 : ∑ j', |(ℓ i j' : ℝ)| ≤ ∑ i', ∑ j', |(ℓ i' j' : ℝ)| :=
      Finset.single_le_sum (f := fun i' => ∑ j', |(ℓ i' j' : ℝ)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  -- growth of the theta functions (S4a), with a nonnegative constant
  obtain ⟨cθ₀, hθ⟩ := U.growth
  have hθ' : ∀ z, ‖U.θ z‖ ≤ exp (max cθ₀ 0 * (1 + ‖z‖ ^ 2)) ∧
      exp (-(max cθ₀ 0 * (1 + ‖z‖ ^ 2))) ≤ ‖U.θ z‖ := fun z => by
    have hz : cθ₀ * (1 + ‖z‖ ^ 2) ≤ max cθ₀ 0 * (1 + ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact ⟨(hθ z).1.trans (exp_le_exp.mpr hz), (exp_le_exp.mpr (neg_le_neg hz)).trans (hθ z).2⟩
  obtain ⟨cb, hcb, hsmall⟩ := U.exists_small_multiple
  obtain ⟨c, hc, hvan⟩ := exists_vanishing
  obtain ⟨CS, hCS, hsiegel⟩ := exists_auxPoly
  set h₁ := log (Fintype.card σ) + Fintype.card σ * (log A + c₀) with hh₁
  have hh₁0 : 0 ≤ h₁ :=
    add_nonneg (log_natCast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (log_nonneg hA1) hc₀))
  let k : Num.Consts := ⟨U.g, Module.finrank ℚ K₀, ⌈C₇⌉₊, Fintype.card σ, c, CS, h₁,
    max cθ₀ 0, cb, A, c₀⟩
  have hk : k.Ok := ⟨hg, hd₀, Nat.ceil_pos.mpr hC₇, hN, hc, hCS, hh₁0, le_max_right _ _, hA1,
    hc₀⟩
  obtain ⟨D₀, -, hD₀⟩ := Num.Consts.exists_D₀ hk
  refine ⟨k.Cbig, Num.Consts.Cbig_pos hk, k.κ, k.μ, D₀,
    fun D hDD₀ hD1 P hPalg hPdeg hheight => ?_⟩
  obtain ⟨hineq, hD4, hD3⟩ := hD₀ D hDD₀
  have hR1 : 1 ≤ k.R D := Num.Consts.one_le_R hk hD1
  have hR0 : 0 < k.R D := by linarith
  have hS1 : 1 ≤ k.Sn D := Num.Consts.one_le_Sn hk hD1
  have hSR : (k.Sn D : ℝ) ≤ k.R D := by
    have := Num.Consts.cS_le_R hk hD1
    have h2 : (k.Sn D : ℝ) ≤ c * k.Sn D := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  -- Stewart's trick (S4b)
  obtain ⟨u, rfl⟩ := U.surjective P
  obtain ⟨b, hb1, hbB, ω, hω, hv⟩ := hsmall (k.R D ^ (2 * U.g)) (one_le_pow₀ hR1) u
  rw [Num.Consts.rpow_pow_neg hR0 hg] at hv
  set v := b • u - ω with hvdef
  set P' := b • U.exp u with hP'
  have hexp : ∀ s : ℕ, U.exp ((s : ℂ) • v) = s • P' := by
    intro s
    rw [Nat.cast_smul_eq_nsmul ℂ, map_nsmul, hvdef, map_sub, map_nsmul,
      (AddMonoidHom.mem_ker).mp hω, sub_zero]
  have hzv : ∀ z : ℂ, ‖z‖ ≤ k.R D → ‖z • v‖ ≤ cb := by
    intro z hz
    rw [norm_smul]
    calc ‖z‖ * ‖v‖ ≤ k.R D * (cb * (k.R D)⁻¹) :=
          mul_le_mul hz hv (norm_nonneg _) hR0.le
      _ = cb := by field_simp
  -- the field generated by the multiples of `P`
  have := finiteDimensional_ratios hPalg
  let F : IntermediateField ℚ ℂ := K₀ ⊔ IntermediateField.adjoin ℚ (PS.ratios (E.ι (U.exp u)))
  have hFd : Module.finrank ℚ F ≤ Module.finrank ℚ K₀ * D :=
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ hPdeg)
  have hPF : InField F (E.ι (U.exp u)) := fun i => le_sup_right (a := K₀) (inField_ratios _ i)
  have hsb : ∀ s : ℕ, (s * b) • U.exp u = s • P' := fun s => (smul_smul s b _).symm
  have hwF : ∀ s, 1 ≤ s → InField F (E.ι (s • P')) := by
    intro s hs
    have := inField_succ_nsmul E hK₀ le_sup_left hPF (s * b - 1)
    rwa [show s * b - 1 + 1 = s * b by have := Nat.mul_le_mul hs hb1; omega, hsb] at this
  -- the normalized points `w s` and their heights
  let w : ℕ → σ → ℂ := fun s => nrep (E.ι (s • P'))
  have halg : ∀ s, 1 ≤ s → ∀ i, IsAlgebraic ℚ (w s i) := fun s hs i =>
    isAlgebraic_of_mem (hwF s hs i)
  have hhw : ∀ s, 1 ≤ s → s ≤ k.Sn D → projectiveHeight (w s) ≤ c₀ := by
    intro s hs hsS
    have hm : ((s * b : ℕ) : ℝ) ≤ k.Cbig * (D : ℝ) ^ k.κ := by
      refine le_trans ?_ (Num.Consts.mult_le (k := k) D)
      push_cast
      exact mul_le_mul (by exact_mod_cast hsS) hbB (Nat.cast_nonneg _) (by positivity)
    have := hheight (s * b) hm
    rw [hsb, height_eq (isAlgPt_iff.mpr (halg s hs))] at this
    exact this
  have haff : ∀ s, 1 ≤ s → s ≤ k.Sn D → affineHeight (w s) ≤ c₀ := fun s hs hsS =>
    (affineHeight_of_one_complex (halg s hs) (nrep_idx _)).trans_le (hhw s hs hsS)
  have hlfk : ∀ s, 1 ≤ s → s ≤ k.Sn D → lf kk (w s) ≠ 0 := fun s hs hsS =>
    lf_kvec_ne_zero (halg s hs) (nrep_idx _) he (hhw s hs hsS) hk₁
  have hlfh : ∀ a : σ → ℤ, (∀ i, |(a i : ℝ)| ≤ A) → ∀ s, 1 ≤ s → s ≤ k.Sn D →
      height (lf a (w s)) ≤ h₁ := by
    intro a ha s hs hsS
    refine (height_lf_le a (halg s hs) hA1 ha).trans ?_
    have := haff s hs hsS
    have hN0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    rw [hh₁]
    gcongr
  -- the points `y s`
  let y : ℕ → Option (Fin U.g) → ℂ := fun s o =>
    Option.elim o (s : ℂ) fun i => lf (ℓ i) (w s) / lf kk (w s)
  have hyF : ∀ s, 1 ≤ s → ∀ o, y s o ∈ F := by
    intro s hs o
    cases o with
    | none => exact natCast_mem _ _
    | some i => exact div_mem (lf_mem _ (hwF s hs)) (lf_mem _ (hwF s hs))
  have hyH : ∀ s, 1 ≤ s → s ≤ k.Sn D → affineHeight (y s) ≤ k.Hy D := by
    intro s hs hsS
    refine (affineHeight_le_sum_complex fun o => isAlgebraic_of_mem (hyF s hs o)).trans ?_
    rw [Fintype.sum_option]
    have h0 : height (y s none) ≤ log (k.Sn D) := by
      have := height_intCast_le (s : ℤ)
      simp only [Int.cast_natCast, Nat.abs_cast] at this
      refine this.trans (log_le_log (by positivity) ?_)
      exact max_le (by exact_mod_cast hS1) (by exact_mod_cast hsS)
    have hi : ∀ i, height (y s (some i)) ≤ 2 * h₁ := fun i => by
      refine (height_div_le_complex (isAlgebraic_lf _ (halg s hs))
        (isAlgebraic_lf _ (halg s hs))).trans ?_
      have := hlfh (ℓ i) (hℓA i) s hs hsS
      have := hlfh kk hkA s hs hsS
      linarith
    have hsum : ∑ i, height (y s (some i)) ≤ U.g * (2 * h₁) := by
      refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
      simp
    show _ ≤ log (k.Sn D) + 2 * U.g * h₁
    linarith
  -- Lemma 12 (Siegel)
  have hdim : 4 * (Module.finrank ℚ K₀ * D) * Num.Consts.S₀ D ≤
      (Num.Consts.Lp D + 1) ^ (U.g + 1) := by
    simp only [Num.Consts.S₀, Num.Consts.Lp]
    calc 4 * (Module.finrank ℚ K₀ * D) * D ^ 10 ≤ D * D * D ^ 10 := by
          have : 4 * Module.finrank ℚ K₀ ≤ D := hD4
          have := Nat.mul_le_mul_right D this
          have := Nat.mul_le_mul_right (D ^ 10) this
          calc 4 * (Module.finrank ℚ K₀ * D) * D ^ 10 = 4 * Module.finrank ℚ K₀ * D * D ^ 10 := by
                ring
            _ ≤ D * D * D ^ 10 := this
      _ = (D ^ 6) ^ 2 := by ring
      _ ≤ (D ^ 6 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (D ^ 6 + 1) ^ (U.g + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨x, hx0, hxb, hxz⟩ := hsiegel U.g (Num.Consts.Lp D) (Num.Consts.S₀ D)
    (Module.finrank ℚ K₀ * D) (k.Hy D) F y hFd (Num.Consts.Hy_nonneg hk D)
    (fun s hs _ => hyF s hs)
    (fun s hs hs' => hyH s hs (hs'.trans (Num.Consts.S₀_le_Sn hk hD1))) hdim
  have hxX : ∀ j, |(x j : ℝ)| ≤ exp (k.X D) := hxb
  -- the auxiliary function
  let φ : Fin U.g → ℂ → ℂ := fun i z => lf (ℓ i) (U.θ (z • v))
  let ψ : ℂ → ℂ := fun z => lf kk (U.θ (z • v))
  have hauxPt : ∀ s : ℕ, auxPt φ ψ s = y s := by
    intro s
    funext o
    cases o with
    | none => rfl
    | some i =>
      change lf (ℓ i) (U.θ ((s : ℂ) • v)) / lf kk (U.θ ((s : ℂ) • v)) = _
      rw [lf_theta_div U, hexp s]
      rfl
  have hψs : ∀ s, 1 ≤ s → s ≤ k.Sn D → ψ s ≠ 0 := by
    intro s hs hsS
    change lf kk (U.θ ((s : ℂ) • v)) ≠ 0
    rw [lf_theta U]
    refine mul_ne_zero (theta_eq U _).1 ?_
    rw [hexp s]
    exact hlfk s hs hsS
  have hzero : ∀ s : ℕ, 1 ≤ s → s ≤ Num.Consts.S₀ D → auxFun x φ ψ s = 0 := by
    intro s hs hs'
    rw [auxFun_eq x φ ψ (hψs s hs (hs'.trans (Num.Consts.S₀_le_Sn hk hD1))), hauxPt s,
      hxz s hs hs', mul_zero]
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ k.R D → (∀ i, ‖φ i z‖ ≤ k.G) ∧ ‖ψ z‖ ≤ k.G := by
    intro z hz
    have hθz : ‖U.θ (z • v)‖ ≤ k.Gθ := by
      refine (hθ' _).1.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)))
      have := pow_le_pow_left₀ (norm_nonneg _) (hzv z hz) 2
      linarith
    have hlf : ∀ a : σ → ℤ, (∀ i, |(a i : ℝ)| ≤ A) → ‖lf a (U.θ (z • v))‖ ≤ k.G := by
      intro a ha
      refine (norm_lf_le a hA0 ha _).trans ?_
      show _ ≤ (Fintype.card σ : ℝ) * A * k.Gθ
      exact mul_le_mul_of_nonneg_left hθz (by positivity)
    exact ⟨fun i => hlf (ℓ i) (hℓA i), hlf kk hkA⟩
  -- Lemma 13: lower bound for `ψ (s)`
  have hψlow : ∀ s, 1 ≤ s → s ≤ k.Sn D →
      exp (-(max cθ₀ 0 * (1 + cb ^ 2) + 2 * k.rW D ^ 2)) ≤ ‖ψ s‖ := by
    intro s hs hsS
    have hsR : ‖(s : ℂ)‖ ≤ k.R D := by
      rw [Complex.norm_natCast]
      exact (Nat.cast_le.mpr hsS).trans hSR
    have hθs : exp (-(max cθ₀ 0 * (1 + cb ^ 2))) ≤ ‖U.θ ((s : ℂ) • v)‖ := by
      refine le_trans (exp_le_exp.mpr (neg_le_neg ?_)) (hθ' _).2
      refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
      have := pow_le_pow_left₀ (norm_nonneg _) (hzv _ hsR) 2
      linarith
    have hcw : HasBoundedHeightCost (w s) (k.rW D) := by
      refine (hasBoundedHeightCost_of_mem (hwF s hs) hFd (haff s hs hsS)).mono ?_
      show _ ≤ 3 + ((Module.finrank ℚ K₀ * D : ℕ) : ℝ) + (h₁ + Fintype.card σ * c₀)
      have : c₀ ≤ Fintype.card σ * c₀ :=
        le_mul_of_one_le_left hc₀ (by exact_mod_cast hN)
      linarith
    have hcl : HasBoundedHeightCost (fun _ : Unit => lf kk (w s)) (k.rW D) := by
      have hH : affineHeight (fun _ : Unit => lf kk (w s)) ≤ h₁ := by
        refine (affineHeight_le_sum_complex fun _ => isAlgebraic_lf _ (halg s hs)).trans ?_
        simpa using hlfh kk hkA s hs hsS
      refine (hasBoundedHeightCost_of_mem (fun _ => lf_mem _ (hwF s hs)) hFd hH).mono ?_
      show _ ≤ 3 + ((Module.finrank ℚ K₀ * D : ℕ) : ℝ) + (h₁ + Fintype.card σ * c₀)
      have : 0 ≤ (Fintype.card σ : ℝ) * c₀ := by positivity
      linarith
    have hwn : ‖nrep (E.ι (U.exp ((s : ℂ) • v)))‖ ≤ exp (k.rW D ^ 2) := by
      rw [hexp s]
      exact (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun i => hcw.norm_le i
    have hln : exp (-(k.rW D ^ 2)) ≤ ‖lf kk (nrep (E.ι (U.exp ((s : ℂ) • v))))‖ := by
      rw [hexp s]
      exact hcl.le_norm (i := ()) (hlfk s hs hsS)
    have := le_norm_lf_theta U kk ((s : ℂ) • v) hθs hwn hln
    change _ ≤ ‖lf kk (U.θ ((s : ℂ) • v))‖
    convert this using 3
    ring
  -- Lemmas 14 and 15: vanishing on `1, …, S`
  have hQs : ∀ s, 1 ≤ s → s ≤ k.Sn D → ∑ j, (∏ o, y s o ^ (j o : ℕ)) * x j = 0 := by
    intro s hs hsS
    have hcy : HasBoundedHeightCost (auxPt φ ψ s) (k.cL D) := by
      rw [hauxPt]
      exact hasBoundedHeightCost_of_mem (hyF s hs) hFd (hyH s hs hsS)
    have := hvan U.g (Num.Consts.Lp D) (Num.Consts.S₀ D) (k.Sn D) (k.R D) k.G (k.X D)
      (max cθ₀ 0 * (1 + cb ^ 2) + 2 * k.rW D ^ 2) (k.cL D) x φ ψ
      (fun i => differentiable_lf_theta U (ℓ i) v) (differentiable_lf_theta U kk v)
      (Nat.one_le_pow _ _ hD1) (Num.Consts.S₀_le_Sn hk hD1) (Num.Consts.cS_le_R hk hD1)
      (Num.Consts.one_le_G hk) hdisc (Num.Consts.X_nonneg hk D) hxX hzero
      (Num.Consts.decay_le hk hD3) hineq s hs hsS (hψs s hs hsS) (hψlow s hs hsS) hcy
    rwa [hauxPt] at this
  -- the zero estimate (S7c)
  obtain ⟨s₀, hs₀1, hs₀le, hs₀P⟩ := hZ ((U.g + 1) * Num.Consts.Lp D + 1) (by omega) P'
    (zPoly x) (zPoly_ne_zero hx0) (totalDegree_zPoly_le x) (by
      intro s hs
      have hsS : s ≤ k.Sn D :=
        Num.Consts.zeros_le (k := k) (Nat.le_ceil C₇) hD1 hs
      simp only [Fin.cons_zero, Fin.cons_succ]
      rcases Nat.eq_zero_or_pos s with rfl | hs1
      · refine ⟨by rwa [zero_smul], ?_⟩
        rw [eval_zPoly]
        simp
      · refine ⟨(lin_ne_zero_iff _ _).mpr (hlfk s hs1 hsS), ?_⟩
        have hy : (fun o : Option (Fin U.g) => Option.elim o (s : ℂ) fun i =>
            PS.lin (ℓ i) (E.ι (s • P')) / PS.lin kk (E.ι (s • P'))) = y s := by
          funext o
          cases o with
          | none => rfl
          | some i => exact lin_div_lin _ _ _
        refine (congrArg (fun f => eval f (zPoly x)) hy).trans ?_
        rw [eval_zPoly, hQs s hs1 hsS, mul_zero])
  refine ⟨s₀ * b, Nat.mul_pos hs₀1 hb1,
    Num.Consts.order_le (k := k) (Nat.le_ceil C₇) hD1 hs₀le hbB, ?_⟩
  rw [← smul_smul]
  exact hs₀P

/-- **Masser's theorem for a simple abelian variety** (Masser 1984, §4): the statement of
`Masser.masser_core`. -/
theorem masser_core (E : ProjGroup σ) (hE : E.IsSimple) (hQ : E.IsDefinedOverQbar)
    (hU : Nonempty (Uniformization E)) (c₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ κ μ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ P : E.G, PS.IsAlgPt (E.ι P) →
      PS.degree (E.ι P) ≤ D →
      (∀ m : ℕ, (m : ℝ) ≤ C * (D : ℝ) ^ κ → PS.height (E.ι (m • P)) ≤ c₀) →
      ∃ T : ℕ, 1 ≤ T ∧ (T : ℝ) ≤ C * (D : ℝ) ^ μ ∧ T • P = 0 := by
  obtain ⟨U⟩ := hU
  rcases Nat.eq_zero_or_pos U.g with hg | hg
  · refine ⟨1, one_pos, 0, 0, fun D _ P _ _ _ => ⟨1, le_rfl, by simp, ?_⟩⟩
    obtain ⟨u, rfl⟩ := U.surjective P
    have hu : u = 0 := funext fun i => absurd i.2 (by omega)
    rw [hu, map_zero, smul_zero]
  · apply masser_core_of_eventually E c₀
    obtain ⟨C, hC, κ, μ, D₀, h⟩ := masser_core_of_pos E hE hQ (max c₀ 0) (le_max_right _ _) U hg
    exact ⟨C, hC, κ, μ, D₀, fun D hD₀ hD1 P hPa hPd hh =>
      h D hD₀ hD1 P hPa hPd fun m hm => (hh m hm).trans (le_max_left _ _)⟩

/-- `masser_core` for an embedded abelian variety with an algebraic model. -/
theorem masser_core_of_hasModel (E : ProjGroup σ) (hE : E.IsSimple)
    (hQ : E.IsDefinedOverQbar) (hM : E.HasModel) (c₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ κ μ : ℕ, ∀ D : ℕ, 1 ≤ D → ∀ P : E.G, PS.IsAlgPt (E.ι P) →
      PS.degree (E.ι P) ≤ D →
      (∀ m : ℕ, (m : ℝ) ≤ C * (D : ℝ) ^ κ → PS.height (E.ι (m • P)) ≤ c₀) →
      ∃ T : ℕ, 1 ≤ T ∧ (T : ℝ) ≤ C * (D : ℝ) ^ μ ∧ T • P = 0 :=
  masser_core E hE hQ (exists_uniformization E hM) c₀

end

end SectionConjecture.Masser.S8a
