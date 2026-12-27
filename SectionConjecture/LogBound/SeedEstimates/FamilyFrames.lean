import SectionConjecture.LogBound.SeedEstimates.AnalyticFrame
import SectionConjecture.LogBound.SeedEstimates.LegFrames
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost

/-!
# Analytic frames from uniform families: the adapted Hodge frame along a leg

Addendum, the moving system (D2, M3–M4), Proposition `prop:disks` and Remark `rem:beyond`
(addendum 616–618). At a transcendental centre the moving flag has no field of coefficients, so
`AnalyticFrame` (#2721, T7) replaces `SmallDisc`. Here we produce analytic frames from standard
data (T7b): a family of matrix functions with uniform bounds on a fixed disc gives, at every
internal parameter, an analytic frame on the small disc of any cost class above the limited
numbers. With `legFrame_uniform_ball` we obtain the analytic frame of the limiting Hodge flag
along the walks of a `HodgeEstimate` with `Good` and `Ready`.

* `FrameFamilyBounds`: the uniform bounds (entrywise holomorphic, invertible, frame, inverse and
  logarithmic derivative bounded, lowering by at most one, Lipschitz at the centre).
* `famGerm`: the internal germ of the family at an internal parameter.
* `AnalyticFrame.of_family`: uniform bounds give an analytic frame reading `famGerm`.
* `AnalyticFrame.of_legFrame_family` and `AnalyticFrame.of_legFrame_flag_family` allow both
  the centre and the direction to depend on the same internal parameter. For independent
  choices one can take the parameter set to be the product of the window and a closed ball.
* `AnalyticFrame.of_legFrame` gives the frame for a fixed direction, indexed by `Fin m`.
* `AnalyticFrame.flag_eq`, `AnalyticFrame.of_legFrame_flag`: the moving flag as the
  externalization of an internal flag (the form of the central case, `CentralDisplay.active`).

The internal index of `Fin m` is `Fin ↑m` for the internal natural `↑m`, which the transfer
does not identify with `m`; `natCast_star` supplies this identity, and the germ is written with
entries indexed by natural numbers (`natEntries`). The degree condition is transferred one
standard pair of indices at a time (`famGerm_lowers`) and the finitely many pairs are combined.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps
open Transport OrientationData

section Family
open scoped Matrix.Norms.Frobenius

/-- The entries of a matrix family, indexed by natural numbers (zero outside the range). -/
def natEntries {α : Type} {m : ℕ} (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) (y : α) (s : ℂ)
    (i j : ℕ) : ℂ :=
  if h : i < m ∧ j < m then Φ y s ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- The natural-number entries give back the family. -/
theorem of_natEntries {α : Type} {m : ℕ} (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) (y : α)
    (s : ℂ) : Matrix.of (fun (i j : Fin m) => natEntries Φ y s i j) = Φ y s := by
  ext i j
  simp [natEntries]

/-- The natural-number entries give back the family, as functions of the disc variable. -/
theorem of_natEntries_fun {α : Type} {m : ℕ} (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ)
    (y : α) : (fun s => Matrix.of (fun (i j : Fin m) => natEntries Φ y s i j)) = Φ y :=
  funext (of_natEntries Φ y)

/-- The matrix of entrywise derivatives of a matrix family. -/
def entryDeriv {m : ℕ} (g : ℂ → Matrix (Fin m) (Fin m) ℂ) (s : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => deriv (fun t => g t i j) s

/-- Uniform bounds for a family of matrix functions on the disc of radius `r`: entrywise
holomorphic, invertible, the frame, its inverse and its logarithmic derivative bounded by `C`,
the logarithmic derivative lowering the degrees `d` by at most one, and Lipschitz at the centre. -/
def FrameFamilyBounds {α : Type} {m : ℕ} (W : Set α) (d : Fin m → ℤ)
    (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) (r C : ℝ) : Prop :=
  ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r → (∀ i j, DifferentiableAt ℂ (fun t => Φ y t i j) s) ∧
    IsUnit (Φ y s) ∧ (∀ i j, ‖Φ y s i j‖ ≤ C) ∧ (∀ i j, ‖(Φ y s)⁻¹ i j‖ ≤ C) ∧
    (∀ i j, ‖((Φ y s)⁻¹ * entryDeriv (Φ y) s) i j‖ ≤ C) ∧
    (∀ i j, d i < d j - 1 → ((Φ y s)⁻¹ * entryDeriv (Φ y) s) i j = 0) ∧
    ∀ i j, ‖Φ y s i j - Φ y 0 i j‖ ≤ C * ‖s‖

/-- The entries of a uniformly bounded family are analytic on the disc. -/
theorem FrameFamilyBounds.analyticAt {α : Type} {m : ℕ} {W : Set α} {d : Fin m → ℤ}
    {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ} {r C : ℝ} (h : FrameFamilyBounds W d Φ r C) {y : α}
    (hy : y ∈ W) {s : ℂ} (hs : ‖s‖ < r) (i j : Fin m) :
    AnalyticAt ℂ (fun t => Φ y t i j) s := by
  have hon : DifferentiableOn ℂ (fun t => Φ y t i j) (Metric.ball 0 r) := fun t ht =>
    ((h y hy t (by simpa using ht)).1 i j).differentiableWithinAt
  exact hon.analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using hs))

/-- The natural-number entries of a uniformly bounded family are analytic on the disc. -/
theorem FrameFamilyBounds.natEntries_analyticAt {α : Type} {m : ℕ} {W : Set α} {d : Fin m → ℤ}
    {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ} {r C : ℝ} (h : FrameFamilyBounds W d Φ r C) {y : α}
    (hy : y ∈ W) {s : ℂ} (hs : ‖s‖ < r) (i j : ℕ) :
    AnalyticAt ℂ (fun t => natEntries Φ y t i j) s := by
  unfold natEntries
  split_ifs with hij
  · exact h.analyticAt hy hs _ _
  · exact analyticAt_const

/-- The logarithmic derivative of a uniformly bounded family, computed entrywise. -/
theorem FrameFamilyBounds.omega_eq {α : Type} {m : ℕ} {W : Set α} {d : Fin m → ℤ}
    {Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ} {r C : ℝ} (h : FrameFamilyBounds W d Φ r C) {y : α}
    (hy : y ∈ W) {s : ℂ} (hs : ‖s‖ < r) :
    LowEnergy.omega (Φ y) s = (Φ y s)⁻¹ * entryDeriv (Φ y) s := by
  unfold LowEnergy.omega
  congr 1
  ext i j
  exact (tread (walked fun i j => h.analyticAt hy hs i j) i j).symm

/-- The internal natural `↑m` is the transfer of the standard natural `m`. -/
theorem natCast_star (m : ℕ) : ∀ᵂ M, ☆(⬡(↑m : ★ℕ) = m) := by
  induction m with
  | zero =>
    eventually M =>
    lin_transfer
    rfl
  | succ m ih =>
    eventually M =>
    have h := ‡ih
    rw [Nat.cast_succ]
    lin_transfer [h]
    intros
    simp_all

section
variable [M : World] [Arith M] [IndexWorld M]

/-- The analytic germ of a standard matrix family at an internal parameter. -/
def famGerm {α : Type} {m : ℕ} (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) (y : ★α) :
    GermSequence (Fin m) :=
  ✧(fun s => Matrix.of fun i j => natEntries Φ y s (Fin.val i) (Fin.val j))

end

/-- Griffiths transversality of the germ at one standard pair of indices (addendum, D2). -/
theorem famGerm_lowers {α : Type} {m : ℕ} (W : Set α) (d : Fin m → ℤ)
    (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) {r C : ℝ} (hΦ : FrameFamilyBounds W d Φ r C)
    (a c : Fin m) (hdc : d a < d c - 1) :
    ∀ᵂ M, ∀ [IndexWorld M] (y : ★α) (z : ★ℂ), ☆(y ∈ W) → ☆(‖z‖ < r) →
      tempo (famGerm Φ y) z a c = 0 := by
  eventually M =>
  intro _ y z hy hz
  have hm := ‡(natCast_star m)
  have ha := ‡(natCast_star a.val)
  have hc := ‡(natCast_star c.val)
  have ta := toIx_fin a
  have tc := toIx_fin c
  unfold Ix.value at ta tc
  unfold tempo famGerm
  rw [asMat_apply]
  lin_transfer [hy, hz, hm, ha, hc, ta, tc]
  intros
  rename_i n ia ic hy' hz' hm' ha' hc' ta' tc'
  simp only [Nat.cast_id] at hm' ha' hc' ta' tc'
  subst hm'
  have e1 : ia = a := Fin.ext (ta'.trans ha')
  have e2 : ic = c := Fin.ext (tc'.trans hc')
  subst e1 e2
  rw [of_natEntries_fun, hΦ.omega_eq hy' hz']
  exact (hΦ _ hy' _ hz').2.2.2.2.2.1 _ _ hdc

/-- Griffiths transversality of the germ: the logarithmic derivative lowers the degrees by at
most one (addendum, D2). -/
theorem famGerm_lowers_all {α : Type} {m : ℕ} (W : Set α) (d : Fin m → ℤ)
    (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) {r C : ℝ} (hΦ : FrameFamilyBounds W d Φ r C) :
    ∀ᵂ M, ∀ [IndexWorld M] (y : ★α) (z : ★ℂ), ☆(y ∈ W) → ☆(‖z‖ < r) →
      ShiftGE d d (-1) (tempo (famGerm Φ y) z) := by
  have h1 : ∀ a c : Fin m, ∀ᵂ M, ∀ [IndexWorld M] (y : ★α) (z : ★ℂ), ☆(y ∈ W) →
      ☆(‖z‖ < r) → d a - d c < -1 → tempo (famGerm Φ y) z a c = 0 := by
    intro a c
    by_cases h : d a < d c - 1
    · exact (famGerm_lowers W d Φ hΦ a c h).mono fun M hM _ _ y z hy hz _ => hM y z hy hz
    · exact Filter.Eventually.of_forall fun M _ _ y z _ _ h' => absurd (by omega) h
  exact (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun c => h1 a c).mono
    fun M hM _ _ y z hy hz a c h => hM a c y z hy hz h

/-- A uniformly bounded family gives, at every internal parameter of `W`, an analytic frame on
the small disc of every cost class above the limited numbers, reading the germ of the family
(addendum, `prop:disks` and `rem:beyond`). -/
theorem AnalyticFrame.of_family {α : Type} {m : ℕ} (W : Set α) (d : Fin m → ℤ)
    (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hΦ : FrameFamilyBounds W d Φ r C) :
    ∀ᵂ M, ∀ [IndexWorld M] {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ y : ★α, ☆(y ∈ W) → ∃ A : AnalyticFrame p (Fin m), A.d = d ∧
        ∀ z, InSmallDisc p z → stroll A.f z = stroll (famGerm Φ y) z := by
  have hnat : ∀ y ∈ W, ∀ s : ℂ, ‖s‖ < r → ∀ i j : ℕ, ‖natEntries Φ y s i j‖ ≤ C ∧
      ‖natEntries Φ y s i j - natEntries Φ y 0 i j‖ ≤ C * ‖s‖ := by
    intro y hy s hs i j
    unfold natEntries
    split_ifs with h
    · exact ⟨(hΦ y hy s hs).2.2.1 _ _, (hΦ y hy s hs).2.2.2.2.2.2 _ _⟩
    · simp only [norm_zero, sub_self]
      exact ⟨hC, mul_nonneg hC (norm_nonneg _)⟩
  eventually M =>
  intro _ p _ low y hy
  classical
  have hm := ‡(natCast_star m)
  have hlow := ‡(famGerm_lowers_all W d Φ hΦ)
  have pC : p ☆C := by
    apply low
    · lin_transfer
      exact hC
    · exact ‡(limited_fixed C)
  -- points of the small disc are in the standard disc of radius `r`
  have disc {z : ★ℂ} (h : InSmallDisc p z) : ☆(‖z‖ < r) := by
    have pr : p ☆(r⁻¹) := by
      apply low
      · lin_transfer
        exact (inv_pos.2 hr).le
      · exact ‡(limited_fixed r⁻¹)
    have h' := h (show (0 : ★ℝ) ≤ ☆(r⁻¹) by lin_transfer; exact (inv_pos.2 hr).le) pr
    rw [abv_cnorm] at h'
    unfold cnorm at h'
    lin_transfer [h']
    intros
    rename_i h''
    rwa [mul_inv_lt_iff₀ hr, one_mul] at h''
  set f := famGerm Φ y with hf
  have unit {z : ★ℂ} (h : InSmallDisc p z) : IsUnit (stroll f z) := by
    have hz := disc h
    unfold stroll
    rw [hf]
    unfold famGerm
    lin_transfer [hy, hz, hm]
    intros
    rename_i n hy' hz' hm'
    simp only [Nat.cast_id] at hm'
    subst hm'
    beta_reduce
    rw [of_natEntries]
    exact (hΦ _ hy' _ hz').2.1
  let G : ★ℂ → GL (Fin m) (★ℂ) := fun z => if h : InSmallDisc p z then (unit h).unit else 1
  have hG {z} (h : InSmallDisc p z) : (G z).val = stroll f z := by
    rw [show G z = (unit h).unit from dite_eq_left h]
    exact (unit h).unit_spec
  refine ⟨⟨d, f, G, fun z => framed (G z).val d, fun {z} h => ?_, fun {z} h => (hG h).symm,
    fun {z} h => hlow y z hy (disc h), fun {z} h => ?_, fun {z} h => ⟨Units.isUnit _, rfl⟩,
    fun {z} h => ?_, fun {q} _ _ {z} h b => ?_⟩, rfl, fun z h => rfl⟩
  · -- walks
    have hz := disc h
    unfold Walks
    rw [hf]
    unfold famGerm
    lin_transfer [hy, hz]
    intros
    exact walked fun i j => hΦ.natEntries_analyticAt (by assumption) (by assumption) _ _
  · -- slow
    intro a c
    have hz := disc h
    refine Holds.of_le pC ?_
    rw [abv_cnorm]
    unfold cnorm tempo
    rw [asMat_apply, hf]
    unfold famGerm
    lin_transfer [hy, hz, hm]
    intros
    rename_i n ia ic hy' hz' hm'
    simp only [Nat.cast_id] at hm'
    subst hm'
    rw [of_natEntries_fun, hΦ.omega_eq hy' hz']
    exact (hΦ _ hy' _ hz').2.2.2.2.1 _ _
  · -- both
    have hz := disc h
    refine ⟨fun a c => ?_, fun a c => ?_⟩
    · rw [hG h]
      refine Holds.of_le pC ?_
      rw [abv_cnorm]
      unfold cnorm stroll
      rw [asMat_apply, hf]
      unfold famGerm
      lin_transfer [hy, hz]
      intros
      exact (hnat _ (by assumption) _ (by assumption) _ _).1
    · rw [Matrix.coe_units_inv, hG h]
      refine Holds.of_le pC ?_
      rw [abv_cnorm]
      unfold cnorm stroll
      rw [hf]
      unfold famGerm
      lin_transfer [hy, hz, hm]
      intros
      rename_i n ia ic hy' hz' hm'
      simp only [Nat.cast_id] at hm'
      subst hm'
      beta_reduce
      rw [of_natEntries]
      exact (hΦ _ hy' _ hz').2.2.2.1 _ _
  · -- near
    have hz := disc h
    intro a c
    rw [hG h, hG (wet_zero p), Matrix.sub_apply]
    have hp : Holds p (☆C : ★ℝ) := by
      rw [holds_self, abs_of_nonneg (by lin_transfer; exact hC)]
      exact pC
    have hq : Holds q (cnorm z) := by
      rw [holds_self, abs_of_nonneg (ComplexAPI.cnorm_nonneg z)]
      exact b
    have hpq := Holds.mul' hp hq
    rw [holds_self, abs_of_nonneg (mul_nonneg (by lin_transfer; exact hC)
      (ComplexAPI.cnorm_nonneg z))] at hpq
    refine Holds.of_le hpq ?_
    rw [abv_cnorm]
    unfold cnorm stroll
    rw [asMat_apply, asMat_apply, hf]
    unfold famGerm
    lin_transfer [hy, hz]
    intros
    exact (hnat _ (by assumption) _ (by assumption) _ _).2

/-- Degrees indexed by natural numbers (zero outside the range). -/
def natDegrees {m : ℕ} (d : Fin m → ℤ) (i : ℕ) : ℤ := if h : i < m then d ⟨i, h⟩ else 0

/-- The internal integer `↑z` is the transfer of the standard integer `z`. -/
theorem intCast_star (z : ℤ) : ∀ᵂ M, ☆(⬡(↑z : ★ℤ) = z) := by
  cases z with
  | ofNat n =>
    eventually M =>
    have h := ‡(natCast_star n)
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    lin_transfer [h]
    intros
    simp_all
  | negSucc n =>
    eventually M =>
    have h := ‡(natCast_star n)
    rw [Int.cast_negSucc, Nat.cast_succ]
    lin_transfer [h]
    intros
    simp only [Nat.cast_id] at *
    subst_vars
    rw [Int.negSucc_eq]

/-- The degrees as an internal vector, at one standard index. -/
theorem natDegrees_entry {m : ℕ} (d : Fin m → ℤ) (a : Fin m) :
    ∀ᵂ M, ∀ [IndexWorld M],
      (d a : ★ℤ) = asVec ℤ (Fin m) ✧(fun i => natDegrees d (Fin.val i)) a := by
  eventually M =>
  intro _
  have hm := ‡(natCast_star m)
  have hz := ‡(intCast_star (d a))
  have ha := ‡(natCast_star a.val)
  have ta := toIx_fin a
  unfold Ix.value at ta
  rw [asVec_apply]
  lin_transfer [hm, hz, ha, ta]
  intros
  rename_i n z k ia hm' hz' ha' ta'
  simp only [Nat.cast_id, Int.cast_id] at *
  subst hm'
  have e : ia = a := Fin.ext (ta'.trans ha')
  subst e
  show z = natDegrees d ia.val
  simp [natDegrees, hz']

/-- The degrees as an internal vector. -/
theorem natDegrees_asVec {m : ℕ} (d : Fin m → ℤ) :
    ∀ᵂ M, ∀ [IndexWorld M],
      (fun a => (d a : ★ℤ)) = asVec ℤ (Fin m) ✧(fun i => natDegrees d (Fin.val i)) :=
  (Filter.eventually_all.2 fun a => natDegrees_entry d a).mono fun _ h _ _ =>
    funext fun a => h a

/-- The moving flag of an analytic frame on `Fin m` with degrees `d`, as an internal flag: at
a point of the small disc where the frame is read by a germ `f`, it is the externalization of
the flag of `f z` with the degrees `d` (the form of `CentralDisplay.active`). -/
theorem AnalyticFrame.flag_eq {m : ℕ} (d : Fin m → ℤ) :
    ∀ᵂ M, ∀ [IndexWorld M] {p : ★ℝ → Prop} (A : AnalyticFrame p (Fin m)), A.d = d →
      ∀ (f : GermSequence (Fin m)) (z : ★ℂ), InSmallDisc p z → stroll A.f z = stroll f z →
        A.F z = asFlt ℂ (Fin m)
          ✧(FlagInterpolation.push (f z)
            (FlagInterpolation.std fun i => natDegrees d (Fin.val i))) := by
  eventually M =>
  intro _ p A hd f z hz hs
  have hdeg0 := ‡(natDegrees_asVec d)
  have hdeg := @hdeg0 _
  rw [← (A.shows hz).eq, ← A.strolls hz, hs, hd, ‡(asFlt_std ℂ) (Fin m) d _ hdeg]
  unfold stroll
  rw [‡(asFlt_push ℂ)]
  congr 1
  lin_transfer
  rfl

end Family

section Hodge
open scoped Matrix.Norms.Elementwise
open Transport HodgeMetric

/-- The derivative of an entry of a differentiable matrix function. -/
theorem deriv_matrix_entry {n : Type} [Fintype n] {g : ℂ → Matrix n n ℂ} {s : ℂ}
    (hg : DifferentiableAt ℂ g s) (i j : n) :
    deriv (fun t => g t i j) s = deriv g s i j := by
  let l := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  exact (l.hasFDerivAt.comp_hasDerivAt s hg.hasDerivAt).deriv

variable [Tangent.Current]

/-- Uniform bounds in ordinary coordinates before passage to the internal germ. -/
theorem legFrame_family_bounds {n : Type} [Fintype n] [DecidableEq n]
    {X : HodgeEstimate n} {d : ℕ} (h : X.Good d) {α : Type} {W : Set α} {u : ℝ}
    (centre : α → X.B.D.Mark) (dir : α → X.ι → ℂ)
    (hr : ∀ x ∈ W, X.Ready (centre x) u) (ha : ∀ x ∈ W, ‖dir x‖ ≤ Real.exp u)
    {m : ℕ} (e : n ≃ Fin m) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ FrameFamilyBounds W (X.e ∘ e.symm)
      (fun x s => (legFrame X (centre x) (dir x) s).submatrix e.symm e.symm) r C := by
  obtain ⟨r, hr0, C, hC⟩ := legFrame_uniform_ball h u
  set C' : ℝ := max (max C 0) (Fintype.card n * (C * C)) with hC'
  refine ⟨r, C', hr0, le_max_of_le_left (le_max_right _ _), ?_⟩
  intro x hx s hs
  let y := centre x
  let a := dir x
  obtain ⟨hd, hu, hb, hbi, hdb, hlow, hlip⟩ := hC y (hr x hx) a (ha x hx) s hs
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hb
  have hCC : C ≤ C' := le_max_of_le_left (le_max_left _ _)
  have hD : entryDeriv (fun s => (legFrame X y a s).submatrix e.symm e.symm) s =
      (deriv (legFrame X y a) s).submatrix e.symm e.symm := by
    ext i j
    exact deriv_matrix_entry hd _ _
  have hinv : (legFrame X y a s |>.submatrix e.symm e.symm)⁻¹ =
      (legFrame X y a s)⁻¹.submatrix e.symm e.symm := Matrix.inv_submatrix_equiv _ _ _
  have hmul : (legFrame X y a s |>.submatrix e.symm e.symm)⁻¹ *
      entryDeriv (fun s => (legFrame X y a s).submatrix e.symm e.symm) s =
      ((legFrame X y a s)⁻¹ * deriv (legFrame X y a) s).submatrix e.symm e.symm := by
    rw [hD, hinv, Matrix.submatrix_mul_equiv]
  refine ⟨fun i j => ?_, (Matrix.isUnit_submatrix_equiv _ _).2 hu, fun i j => ?_,
    fun i j => ?_, fun i j => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · exact ((Matrix.entryLinearMap ℂ ℂ (e.symm i) (e.symm j)).toContinuousLinearMap
      |>.differentiableAt).comp s hd
  · show ‖legFrame X y a s (e.symm i) (e.symm j)‖ ≤ C'
    exact (Matrix.norm_entry_le_entrywise_sup_norm (legFrame X y a s)).trans (hb.trans hCC)
  · rw [hinv]
    show ‖(legFrame X y a s)⁻¹ (e.symm i) (e.symm j)‖ ≤ C'
    exact (Matrix.norm_entry_le_entrywise_sup_norm (legFrame X y a s)⁻¹).trans (hbi.trans hCC)
  · rw [hmul]
    show ‖((legFrame X y a s)⁻¹ * deriv (legFrame X y a) s) (e.symm i) (e.symm j)‖ ≤ C'
    have h1 := Matrix.norm_entry_le_entrywise_sup_norm
      ((legFrame X y a s)⁻¹ * deriv (legFrame X y a) s) (i := e.symm i) (j := e.symm j)
    have h2 := norm_mul_le_card (legFrame X y a s)⁻¹ (deriv (legFrame X y a) s)
    have h3 : (Fintype.card n : ℝ) * (‖(legFrame X y a s)⁻¹‖ * ‖deriv (legFrame X y a) s‖) ≤
        Fintype.card n * (C * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hbi hdb (norm_nonneg _) hC0) (Nat.cast_nonneg _)
    exact h1.trans (h2.trans (h3.trans (le_max_right _ _)))
  · rw [hmul]
    exact hlow _ _ hij
  · show ‖(legFrame X y a s - legFrame X y a 0) (e.symm i) (e.symm j)‖ ≤ C' * ‖s‖
    exact (Matrix.norm_entry_le_entrywise_sup_norm
      (legFrame X y a s - legFrame X y a 0)).trans
      (hlip.trans (mul_le_mul_of_nonneg_right hCC (norm_nonneg _)))

/-- The germ at a marked centre, with the direction specified by the same parameter.
For example `x` can carry both a lift of a displaced centre and the direction obtained
by evaluating the arc data there ([M] 4870–4919). -/
theorem AnalyticFrame.of_legFrame_family {n : Type} [Fintype n] [DecidableEq n]
    {X : HodgeEstimate n} {d : ℕ} (h : X.Good d) {α : Type} {W : Set α} {u : ℝ}
    (centre : α → X.B.D.Mark) (dir : α → X.ι → ℂ)
    (hr : ∀ x ∈ W, X.Ready (centre x) u) (ha : ∀ x ∈ W, ‖dir x‖ ≤ Real.exp u)
    {m : ℕ} (e : n ≃ Fin m) :
    ∀ᵂ M, ∀ [IndexWorld M] {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ x : ★α, ☆(x ∈ W) → ∃ A : AnalyticFrame p (Fin m), A.d = X.e ∘ e.symm ∧
        ∀ z, InSmallDisc p z → stroll A.f z =
          stroll (famGerm (fun x s =>
            (legFrame X (centre x) (dir x) s).submatrix e.symm e.symm) x) z := by
  obtain ⟨r, C, hr0, hC, hb⟩ := legFrame_family_bounds h centre dir hr ha e
  exact AnalyticFrame.of_family W (X.e ∘ e.symm) _ hr0 hC hb

/-- The analytic frame of the limiting Hodge flag along the walks in a bounded direction from the
centres of a ready family, for a `HodgeEstimate` with `Good` (addendum, D2, `prop:disks` and
`rem:beyond`; #2721, T7b). The frame index is numbered by `e`. -/
theorem AnalyticFrame.of_legFrame {n : Type} [Fintype n] [DecidableEq n] {X : HodgeEstimate n}
    {d : ℕ} (h : X.Good d) {W : Set X.B.D.Mark} {u : ℝ} (hr : ∀ y ∈ W, X.Ready y u)
    {a : X.ι → ℂ} (ha : ‖a‖ ≤ Real.exp u) {m : ℕ} (e : n ≃ Fin m) :
    ∀ᵂ M, ∀ [IndexWorld M] {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ y : ★X.B.D.Mark, ☆(y ∈ W) → ∃ A : AnalyticFrame p (Fin m), A.d = X.e ∘ e.symm ∧
        ∀ z, InSmallDisc p z → stroll A.f z =
          stroll (famGerm (fun y s => (legFrame X y a s).submatrix e.symm e.symm) y) z := by
  exact AnalyticFrame.of_legFrame_family h id (fun _ => a) hr (fun _ _ => ha) e

/-- The flag of the prescribed arc at every point of one small disc. The direction
can vary with the mark in a bounded family. It is fixed before choosing the disc parameter
and taking the circle samples (trwindow 25–59). -/
theorem AnalyticFrame.of_legFrame_flag_family {n : Type} [Fintype n] [DecidableEq n]
    {X : HodgeEstimate n} {d : ℕ} (h : X.Good d) {α : Type} {W : Set α} {u : ℝ}
    (centre : α → X.B.D.Mark) (dir : α → X.ι → ℂ)
    (hr : ∀ x ∈ W, X.Ready (centre x) u) (ha : ∀ x ∈ W, ‖dir x‖ ≤ Real.exp u)
    {m : ℕ} (e : n ≃ Fin m) :
    ∀ᵂ M, ∀ [IndexWorld M] {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ x : ★α, ☆(x ∈ W) → ∃ A : AnalyticFrame p (Fin m), A.d = X.e ∘ e.symm ∧
        ∀ z, InSmallDisc p z → A.F z = asFlt ℂ (Fin m)
          ✧(FlagInterpolation.push
            (⬡(famGerm (fun x s =>
              (legFrame X (centre x) (dir x) s).submatrix e.symm e.symm) x) z)
            (FlagInterpolation.std fun i => natDegrees (X.e ∘ e.symm) (Fin.val i))) := by
  eventually M =>
  intro _ p _ low x hx
  obtain ⟨A, hd, hs⟩ := ‡(AnalyticFrame.of_legFrame_family h centre dir hr ha e) low x hx
  exact ⟨A, hd, fun z hz => ‡(AnalyticFrame.flag_eq (X.e ∘ e.symm)) A hd _ z hz (hs z hz)⟩

/-- `AnalyticFrame.of_legFrame` with the moving flag as an internal flag: on the small disc it is
the externalization of the flag of the germ of the adapted Hodge frame, with the degrees
`X.e ∘ e.symm` (addendum, D2 and `prop:disks`). At `z = 0` this is the limiting Hodge flag at
the centre `y`, the flag of the central case. -/
theorem AnalyticFrame.of_legFrame_flag {n : Type} [Fintype n] [DecidableEq n]
    {X : HodgeEstimate n} {d : ℕ} (h : X.Good d) {W : Set X.B.D.Mark} {u : ℝ}
    (hr : ∀ y ∈ W, X.Ready y u) {a : X.ι → ℂ} (ha : ‖a‖ ≤ Real.exp u) {m : ℕ} (e : n ≃ Fin m) :
    ∀ᵂ M, ∀ [IndexWorld M] {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ y : ★X.B.D.Mark, ☆(y ∈ W) → ∃ A : AnalyticFrame p (Fin m), A.d = X.e ∘ e.symm ∧
        ∀ z, InSmallDisc p z → A.F z = asFlt ℂ (Fin m)
          ✧(FlagInterpolation.push
            (⬡(famGerm (fun y s => (legFrame X y a s).submatrix e.symm e.symm) y) z)
            (FlagInterpolation.std fun i => natDegrees (X.e ∘ e.symm) (Fin.val i))) := by
  exact AnalyticFrame.of_legFrame_flag_family h id (fun _ => a) hr (fun _ _ => ha) e

end Hodge

end

end SectionConjecture.LogBound.SeedEstimates
