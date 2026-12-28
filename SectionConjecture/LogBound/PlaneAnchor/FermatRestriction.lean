import SectionConjecture.LogBound.PlaneAnchor.PlaneSmoothing
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Geo.Betti.Path

/-!
# Detecting a class on the projective Fermat fibre from its affine chart

Prefix III of #2920. The affine coordinates occur in the order (y, 1, x).
The chart is given by its homogeneous coordinates. No embedding or
dimension assumptions on the chart are needed from the caller.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.FermatRestriction

open AlgebraicGeometry PSpace Filter Topology
open OAI.NumberTheory.Transcendence Analytic Betti

/-- Near a vector with two nonzero coordinates, a diagonal equation of degree `d`
can be solved by moving the third coordinate and adjusting the `k`-th one. -/
theorem exists_diag_curve {d : ℕ} (hd : d ≠ 0) (c : Fin 3 → ℂ) {i k l : Fin 3}
    (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) {v : Fin 3 → ℂ} (hk : v k ≠ 0)
    (hck : c k ≠ 0) :
    ∃ w : ℂ → Fin 3 → ℂ, ContinuousAt w 0 ∧ w 0 = v ∧ ∀ t, w t i = v i ∧
      w t l = v l + t ∧ c i * w t i ^ d + c k * w t k ^ d + c l * w t l ^ d =
        c i * v i ^ d + c k * v k ^ d + c l * v l ^ d := by
  let r : ℂ → ℂ := fun t => 1 - c l * ((v l + t) ^ d - v l ^ d) / (c k * v k ^ d)
  have hr0 : r 0 = 1 := by simp [r]
  have hr : Continuous r := by fun_prop
  let w : ℂ → Fin 3 → ℂ := fun t =>
    Function.update (Function.update v l (v l + t)) k (v k * r t ^ ((d : ℂ)⁻¹))
  have wi (t : ℂ) : w t i = v i := by
    simp [w, Function.update_of_ne hik, Function.update_of_ne hil]
  have wl (t : ℂ) : w t l = v l + t := by
    simp [w, Function.update_of_ne hkl.symm]
  have wk (t : ℂ) : w t k = v k * r t ^ ((d : ℂ)⁻¹) := by simp [w]
  refine ⟨w, ?_, ?_, fun t => ⟨wi t, wl t, ?_⟩⟩
  · rw [continuousAt_pi]
    intro m
    by_cases hmk : m = k
    · subst hmk
      simp only [wk]
      refine continuousAt_const.mul ((continuousAt_cpow_const ?_).comp hr.continuousAt)
      rw [hr0]
      exact Complex.one_mem_slitPlane
    · by_cases hml : m = l
      · subst hml
        simp only [wl]
        fun_prop
      · simp only [w, Function.update_of_ne hmk, Function.update_of_ne hml]
        exact continuousAt_const
  · funext m
    by_cases hmk : m = k
    · subst hmk
      rw [wk, hr0, Complex.one_cpow, mul_one]
    · by_cases hml : m = l
      · subst hml
        rw [wl, add_zero]
      · simp only [w, Function.update_of_ne hmk, Function.update_of_ne hml]
  · have hne : c k * v k ^ d ≠ 0 := mul_ne_zero hck (pow_ne_zero _ hk)
    have hpow : w t k ^ d = v k ^ d * r t := by
      rw [wk, mul_pow, Complex.cpow_nat_inv_pow _ hd]
    rw [wi, wl, hpow]
    simp only [r]
    field_simp
    ring

/-- A nonzero solution of the Fermat equation moves along a curve of solutions
whose projective classes differ from its own for every nonzero parameter. -/
theorem exists_fermat_curve {d : ℕ} (hd : d ≠ 0) {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (hG : v 2 ^ d + v 0 ^ d - v 1 ^ d = 0) :
    ∃ w : ℂ → Fin 3 → ℂ, ContinuousAt w 0 ∧ w 0 = v ∧
      (∀ t, w t 2 ^ d + w t 0 ^ d - w t 1 ^ d = 0) ∧
      ∃ i l : Fin 3, v i ≠ 0 ∧ ∀ t, w t i = v i ∧ w t l = v l + t := by
  let c : Fin 3 → ℂ := ![1, -1, 1]
  have hc (m : Fin 3) : c m ≠ 0 := by fin_cases m <;> simp [c]
  have hG' (u : Fin 3 → ℂ) : u 2 ^ d + u 0 ^ d - u 1 ^ d =
      c 0 * u 0 ^ d + c 1 * u 1 ^ d + c 2 * u 2 ^ d := by simp [c]; ring
  have two : (v 0 ≠ 0 ∧ v 1 ≠ 0) ∨ (v 0 ≠ 0 ∧ v 2 ≠ 0) ∨ (v 1 ≠ 0 ∧ v 2 ≠ 0) := by
    by_contra h
    simp only [not_or, not_and_or, not_not] at h
    apply hv
    have p0 : (0 : ℂ) ^ d = 0 := zero_pow hd
    funext m
    fin_cases m <;> simp only [Pi.zero_apply] <;>
      rcases h with ⟨h1 | h1, h2 | h2, h3 | h3⟩ <;>
      simp_all [pow_eq_zero_iff hd]
  rcases two with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨w, hw, hw0, hwt⟩ := exists_diag_curve hd c (i := 0) (k := 1) (l := 2)
      (by decide) (by decide) (by decide) h1 (hc 1)
    refine ⟨w, hw, hw0, fun t => ?_, 0, 2, h0, fun t => ⟨(hwt t).1, (hwt t).2.1⟩⟩
    rw [hG', (hwt t).2.2, ← hG', hG]
  · obtain ⟨w, hw, hw0, hwt⟩ := exists_diag_curve hd c (i := 0) (k := 2) (l := 1)
      (by decide) (by decide) (by decide) h2 (hc 2)
    refine ⟨w, hw, hw0, fun t => ?_, 0, 1, h0, fun t => ⟨(hwt t).1, (hwt t).2.1⟩⟩
    have e := (hwt t).2.2
    rw [hG', ← hG, hG']
    linear_combination e
  · obtain ⟨w, hw, hw0, hwt⟩ := exists_diag_curve hd c (i := 1) (k := 2) (l := 0)
      (by decide) (by decide) (by decide) h2 (hc 2)
    refine ⟨w, hw, hw0, fun t => ?_, 1, 0, h1, fun t => ⟨(hwt t).1, (hwt t).2.1⟩⟩
    have e := (hwt t).2.2
    rw [hG', ← hG, hG']
    linear_combination e

variable {d : ℕ} {S : Scheme.{0}} {Z : PSpace.Embedded S (Fin 3)} {s : S.pt ℂ}

/-- The fibre embeds into the projective plane. -/
theorem isInducing_fibre_incl : IsInducing (Z.incl (s := s)) := by
  have h1 : IsInducing (fun x : Z.π.An s => (Z.π.pt x.val, Z.j.pt x.val)) :=
    Z.isEmbedding.isInducing.comp IsInducing.subtypeVal
  have e : (fun x : Z.π.An s => (Z.π.pt x.val, Z.j.pt x.val)) =
      (fun p => (s, p)) ∘ Z.incl := by
    funext x
    simp [Embedded.incl, x.property]
  rw [e] at h1
  exact IsInducing.of_comp
    (continuous_iff_continuousAt.mpr fun x => (Z.hol_incl x).continuousAt) (by fun_prop) h1

/-- The inclusion of the fibre into the projective plane is continuous. -/
theorem continuous_fibre_incl : Continuous (Z.incl (s := s)) :=
  continuous_iff_continuousAt.mpr fun x => (Z.hol_incl x).continuousAt

variable (hZ : ∀ {y : CP (Fin 3)} {v : Fin 3 → ℂ}, Rep y v →
  (y ∈ Z.image s ↔ v 2 ^ d + v 0 ^ d - v 1 ^ d = 0))
include hZ

/-- Homogeneous coordinates of a fibre point solve the Fermat equation. -/
theorem fermat_rep_eq {x : Z.π.An s} {v : Fin 3 → ℂ} (h : Rep (Z.incl x) v) :
    v 2 ^ d + v 0 ^ d - v 1 ^ d = 0 :=
  (hZ h).mp ⟨x, rfl⟩

/-- No point of the fibre is isolated. -/
theorem fermat_exists_ne (hd : d ≠ 0) (x : Z.π.An s) {W : Set (CP (Fin 3))}
    (hW : W ∈ 𝓝 (Z.incl x)) : ∃ y : Z.π.An s, Z.incl y ∈ W ∧ y ≠ x := by
  obtain ⟨v, hv⟩ := exists_rep (Z.incl x)
  obtain ⟨w, hw, hw0, hG, i, l, hi, hwt⟩ :=
    exists_fermat_curve hd (CP.rep_ne_zero hv) (fermat_rep_eq hZ hv)
  have hwne (t : ℂ) : w t ≠ 0 := fun h => hi (by rw [← (hwt t).1, h, Pi.zero_apply])
  have hp : ContinuousAt (fun t => CP.proj (w t)) 0 := by
    have := (CP.regAt_proj (k := .hol) (CP.rep_ne_zero hv)).continuousAt
    rw [← hw0] at this
    exact this.comp hw
  have hp0 : CP.proj (w 0) = Z.incl x := by rw [hw0]; exact CP.proj_of_rep hv
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), CP.proj (w t) ∈ W :=
    hp (show W ∈ 𝓝 (CP.proj (w 0)) by rw [hp0]; exact hW)
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : {t : ℂ | t ≠ 0} ∈ 𝓝[≠] (0 : ℂ))).exists
  obtain ⟨y, hy⟩ : CP.proj (w t) ∈ Z.image s := (hZ (CP.rep_proj (hwne t))).mpr (hG t)
  refine ⟨y, hy ▸ ht, fun hyx => ht0 ?_⟩
  have hr : Rep (Z.incl x) (w t) := by
    rw [← hyx]
    exact hy ▸ CP.rep_proj (hwne t)
  have e := hv.cross hr i l
  rw [(hwt t).1, (hwt t).2] at e
  have : v i * t = 0 := by linear_combination e
  exact (mul_eq_zero.mp this).resolve_left hi

/-- Every point of the fibre has positive complex dimension. -/
theorem fermat_cdim_pos (hd : d ≠ 0) [Smooth Z.π] (x : Z.π.An s) : 0 < cdim x := by
  by_contra h0
  have hx0 : HasDim x 0 := by
    have : cdim x = 0 := by omega
    exact this ▸ hasDim_cdim x
  obtain ⟨e, hx⟩ := hx0
  obtain ⟨W, hWo, hW⟩ := isInducing_fibre_incl.isOpen_iff.mp e.open_source
  have hxW : Z.incl x ∈ W := by
    rw [← Set.mem_preimage, hW]
    exact hx
  obtain ⟨y, hyW, hne⟩ := fermat_exists_ne hZ hd x (hWo.mem_nhds hxW)
  have hy : y ∈ e.source := by
    rw [← hW]
    exact hyW
  exact hne (by rw [← e.left_inv hy, ← e.left_inv hx, Subsingleton.elim (e y) (e x)])

variable (j : C({q : ℂ × ℂ // q.1 ^ d + q.2 ^ d = 1}, Z.π.An s))
    (hj : ∀ q, Rep (Z.j.pt (j q).val) ![q.val.2, 1, q.val.1])
include hj

omit hZ in
/-- Chart points have nonzero middle coordinate. -/
theorem chart_inChart (q : {q : ℂ × ℂ // q.1 ^ d + q.2 ^ d = 1}) : InChart (Z.incl (j q)) 1 :=
  (hj q).inChart_iff.mpr (by simp)

omit hZ in
/-- Normalizing the middle coordinate of a chart point recovers `(y, 1, x)`. -/
theorem chart_normVec (q : {q : ℂ × ℂ // q.1 ^ d + q.2 ^ d = 1}) (m : Fin 3) :
    normVec 1 (Z.incl (j q)) m = ![q.val.2, 1, q.val.1] m := by
  have := (hj q).mul_normVec (chart_inChart j hj q) m
  simpa [Embedded.incl] using this

/-- The chart is the locus where the middle coordinate does not vanish. -/
theorem chart_mem_range {x : Z.π.An s} (h : InChart (Z.incl x) 1) : x ∈ Set.range j := by
  have hw := h.rep
  have h1 := h.normVec_self
  have e := fermat_rep_eq hZ hw
  rw [h1, one_pow] at e
  let q : {q : ℂ × ℂ // q.1 ^ d + q.2 ^ d = 1} :=
    ⟨(normVec 1 (Z.incl x) 2, normVec 1 (Z.incl x) 0), by linear_combination e⟩
  refine ⟨q, Z.injective_incl s ((hj q).unique ?_)⟩
  convert hw using 1
  funext m
  fin_cases m <;> simp [q, h1]

omit hZ in
/-- The affine chart carries the induced topology. -/
theorem chart_isInducing : IsInducing j := by
  rw [isInducing_iff_nhds]
  intro q
  refine le_antisymm (j.continuous.tendsto q).le_comap ?_
  let Φ : Z.π.An s → ℂ × ℂ := fun x => (normVec 1 (Z.incl x) 2, normVec 1 (Z.incl x) 0)
  have hΦj : Φ ∘ j = Subtype.val := by
    funext q'
    simp [Φ, chart_normVec j hj]
  have hΦ : ContinuousAt Φ (j q) := by
    have hn := ((CP.regAt_normVec (k := .hol) (chart_inChart j hj q)).continuousAt).comp
      continuous_fibre_incl.continuousAt
    exact ((continuous_apply 2).continuousAt.comp hn).prodMk
      ((continuous_apply 0).continuousAt.comp hn)
  rw [IsInducing.subtypeVal.nhds_eq_comap q]
  calc comap j (𝓝 (j q)) ≤ comap j (comap Φ (𝓝 (Φ (j q)))) := comap_mono hΦ.le_comap
    _ = comap Subtype.val (𝓝 q.val) := by
      rw [comap_comap, hΦj, show Φ (j q) = q.val from congrFun hΦj q]

/-- Only finitely many points at infinity are missing from the chart. -/
theorem chart_countable_compl (hd : d ≠ 0) : (Set.range j)ᶜ.Countable := by
  have hinf (x : Z.π.An s) (hx : x ∉ Set.range j) : InChart (Z.incl x) 2 ∧
      normVec 2 (Z.incl x) 1 = 0 ∧ normVec 2 (Z.incl x) 0 ^ d + 1 = 0 := by
    obtain ⟨v, hv⟩ := exists_rep (Z.incl x)
    have hv1 : v 1 = 0 := by
      by_contra h
      exact hx (chart_mem_range hZ j hj (hv.inChart_iff.mpr (isUnit_iff_ne_zero.mpr h)))
    have e := fermat_rep_eq hZ hv
    rw [hv1, zero_pow hd, sub_zero] at e
    have hv2 : v 2 ≠ 0 := by
      intro h2
      rw [h2, zero_pow hd, zero_add] at e
      have hv0 := pow_eq_zero_iff hd |>.mp e
      apply CP.rep_ne_zero hv
      funext m
      fin_cases m <;> simp [hv0, hv1, h2]
    have h2 : InChart (Z.incl x) 2 := hv.inChart_iff.mpr (isUnit_iff_ne_zero.mpr hv2)
    have hn1 : normVec 2 (Z.incl x) 1 = 0 := by
      have := hv.mul_normVec h2 1
      rw [hv1] at this
      exact (mul_eq_zero.mp this).resolve_left hv2
    have e' := fermat_rep_eq hZ h2.rep
    rw [h2.normVec_self, hn1, zero_pow hd, sub_zero, one_pow] at e'
    exact ⟨h2, hn1, by linear_combination e'⟩
  let p : Polynomial ℂ := Polynomial.X ^ d + Polynomial.C 1
  have hp : p ≠ 0 := Polynomial.X_pow_add_C_ne_zero (Nat.pos_of_ne_zero hd) 1
  refine Set.MapsTo.countable_of_injOn (f := fun x => normVec 2 (Z.incl x) 0)
    (t := (p.roots.toFinset : Set ℂ)) ?_ ?_ (Set.toFinite _).countable
  · intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp,
      Polynomial.IsRoot.def, p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C]
    exact (hinf x hx).2.2
  · intro x hx x' hx' e
    obtain ⟨h2, h21, -⟩ := hinf x hx
    obtain ⟨h2', h21', -⟩ := hinf x' hx'
    refine Z.injective_incl s (h2.rep.unique ?_)
    convert h2'.rep using 1
    funext m
    fin_cases m
    · exact e
    · simp [h21, h21']
    · simp [h2.normVec_self, h2'.normVec_self]

/-- A class on the fibre is detected by loops in the affine chart. -/
theorem chart_detects (hd : d ≠ 0) [Smooth Z.π] (c : cohom ℚ (Z.π.An s) 1)
    (hc : ∀ (q₀ : {q : ℂ × ℂ // q.1 ^ d + q.2 ^ d = 1}) (q : Path q₀ q₀),
      loopValue (q.map j.continuous) c = 0) : c = 0 := by
  obtain ⟨hdense, -, hsurj⟩ := paths_removal (fermat_cdim_pos hZ hd) j (chart_isInducing j hj)
    (chart_countable_compl hZ j hj hd)
  have := CManifold.lpc (Z.π.An s)
  refine loopValue_ext fun x p => ?_
  rw [map_zero]
  obtain ⟨q₀, hq₀⟩ := hdense.exists_mem_open (IsOpen.pathComponent x)
    ⟨x, mem_pathComponent_self x⟩
  let γ : Path (j q₀) x := (hq₀ : Joined x (j q₀)).somePath.symm
  rw [← loopValue_conj γ p]
  obtain ⟨r, hr⟩ := hsurj q₀ q₀ (Path.Homotopic.Quotient.mk ((γ.trans p).trans γ.symm))
  induction r using Path.Homotopic.Quotient.ind with | mk r => ?_
  dsimp only at hr
  rw [← Path.Homotopic.Quotient.mk_map] at hr
  rw [← loopValue_homotopic (Path.Homotopic.Quotient.eq.mp hr)]
  exact hc q₀ r

end SectionConjecture.LogBound.PlaneAnchor.FermatRestriction

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems IteratedPeriods.Etale
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open PlaneEquation

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {d : ℕ} [NeZero d] {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option (Terms d)) S.A} {n : Type} [Fintype n] [DecidableEq n]
    {P : PlaneChart S z F} {Y : Panel 2 S.H n}

/-- Restriction to the affine chart detects rational first cohomology. -/
theorem fermat_restriction {B : PlaneSection P Y} {A : Plain E (Terms d)}
    (M : PlaneSmoothing B A)
    (j : C({q : ℂ × ℂ // q.1 ^ d + q.2 ^ d = 1}, (universal A).pt (A.H.seat M.fermat)))
    (hj : ∀ q, PSpace.Rep ((model A.X).j.pt (j q).val) ![q.val.2, 1, q.val.1]) :
    ∀ c : cohom ℚ ((universal A).pt (A.H.seat M.fermat)) 1,
      (∀ (q₀ : {q : ℂ × ℂ // q.1 ^ d + q.2 ^ d = 1}) (q : Path q₀ q₀),
        loopValue (q.map j.continuous) c = 0) → c = 0 := by
  haveI := M.smooth
  intro c hc
  refine FermatRestriction.chart_detects (fun h => ?_) j hj (NeZero.ne d) c hc
  rw [mem_fibre A M.fermat h, M.equation, map_sub, map_add, map_pow, map_pow, map_pow,
    MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X]

end SectionConjecture.LogBound.PlaneAnchor
