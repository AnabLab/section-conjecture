import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.MvPowerSeries.Rename
import OAI.NumberTheory.ShaAV.Analytic.At
import OAI.NumberTheory.ShaAV.Disc.Reversion
import OAI.NumberTheory.ShaAV.Smooth.MultiDual

/-!
# Convergence of formal simple roots

For the complex implicit-function step of the root charts in `trradius.tex`, lines 303–307,
translate the root to zero and adjoin one variable. Removing the parameter-linear terms
and dividing by the derivative gives a system tangent to the identity. Its convergent
inverse recovers the translated root after a linear substitution.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.Analytic

open MvPowerSeries OAI.NumberTheory.RankCircuits.EC

namespace SimpleRoot

local notation "w∞" => World.inf (RingEquiv.refl ℂ)

section

/-- A formal series represents a complex function in a neighbourhood of zero. -/
def AtZero {σ : Type*} (F : MvPowerSeries σ ℂ) : Prop :=
  ∃ f : (σ → ℂ) → ℂ, w∞.HasSeriesAt f 0 F

variable {σ : Type*} [Finite σ]

/-- The bound in total degree used for the complex charts in `blueprint/Proof-Displacement.md`
§§3–4 is equivalent to convergence near zero. -/
theorem atZero_iff {F : MvPowerSeries σ ℂ} : AtZero F ↔
    ∃ C R : ℝ, 0 < R ∧ ∀ n, ‖MvPowerSeries.coeff n F‖ ≤ C * R ^ Finsupp.degree n := by
  constructor
  · rintro ⟨f, a, ha, hf⟩
    have hr : 0 < a / 2 := half_pos ha
    obtain ⟨C, hC⟩ := hf.converges.exists_gauss (s := fun _ => a / 2)
      (fun _ => half_lt_self ha)
    refine ⟨C, (a / 2)⁻¹, inv_pos.mpr hr, fun n => ?_⟩
    have hn := hC.coeff_uniform hr n
    rw [World.v_inf, RingEquiv.refl_apply] at hn
    rw [inv_pow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hr _)).mpr hn
  · rintro ⟨C, R, hR, hF⟩
    have hC : w∞.CoeffBound (fun _ => R⁻¹) F C := by
      intro n
      rw [World.monomialValue_const, World.v_inf, RingEquiv.refl_apply,
        inv_pow, ← div_eq_mul_inv]
      exact (div_le_iff₀ (pow_pos hR _)).mpr (hF n)
    refine ⟨w∞.sum F, R⁻¹, inv_pos.mpr hR, ?_⟩
    simpa only [zero_add] using hC.converges.hasSeries

/-- Reversion of a convergent system with identity linear part converges on a common smaller
polydisc. This gives the complex implicit-function step of `trradius.tex`, lines 303–307. -/
theorem atZero_revert {f : σ → MvPowerSeries σ ℂ} (hf : Unipotent f)
    (hg : ∀ i, AtZero (f i)) (i : σ) : AtZero (revert f i) := by
  have hfamily (j : σ) : ∃ a : ℝ, 0 < a ∧ w∞.Converges (fun _ => a) (f j) := by
    obtain ⟨g, a, ha, h⟩ := hg j
    exact ⟨a, ha, h.converges⟩
  choose a ha hconv using hfamily
  obtain ⟨r, hr, hra⟩ := World.exists_pos_lt ha
  have hgauss (j : σ) : ∃ C, w∞.Gauss (fun _ => r) (f j) C :=
    (hconv j).exists_gauss (fun _ => hra j)
  choose C hC using hgauss
  obtain ⟨B, hB⟩ := (Set.finite_range C).bddAbove
  let bound := max r B
  have hrB : r ≤ bound := le_max_left r B
  have hb (j : σ) : w∞.Gauss (fun _ => r) (f j) bound :=
    (hC j).mono ((hB (Set.mem_range_self j)).trans (le_max_right r B))
  let s := r ^ 2 / (w∞.loss 8 * bound)
  have hs : 0 < s :=
    div_pos (pow_pos hr _) (mul_pos (by norm_num) (hr.trans_le hrB))
  have hinv := w∞.gauss_revert hf hr hrB hb hs le_rfl i
  refine ⟨w∞.sum (revert f i), s, hs, ?_⟩
  simpa only [zero_add] using hinv.converges.hasSeries

end

section
variable {σ τ : Type*} {F G : MvPowerSeries σ ℂ}

private lemma atZero_C (a : ℂ) : AtZero (C (σ := σ) a) :=
  ⟨_, w∞.hasSeriesAt_C 0 a⟩

private lemma atZero_X (i : σ) : AtZero (X (R := ℂ) i) :=
  ⟨fun y => y i, by simpa using w∞.hasSeriesAt_apply 0 i⟩

private lemma AtZero.add (hF : AtZero F) (hG : AtZero G) : AtZero (F + G) := by
  obtain ⟨_, hf⟩ := hF
  obtain ⟨_, hg⟩ := hG
  exact ⟨_, hf.add hg⟩

private lemma AtZero.sub (hF : AtZero F) (hG : AtZero G) : AtZero (F - G) := by
  obtain ⟨_, hf⟩ := hF
  obtain ⟨_, hg⟩ := hG
  exact ⟨_, hf.sub hg⟩

private lemma atZero_sum (s : Finset τ) {U : τ → MvPowerSeries σ ℂ}
    (h : ∀ i, AtZero (U i)) : AtZero (∑ i ∈ s, U i) := by
  unfold AtZero at h
  choose f hf using h
  exact ⟨_, w∞.hasSeriesAt_sum (u := f) s (fun i _ => hf i)⟩

variable [Finite σ]

private lemma AtZero.mul (hF : AtZero F) (hG : AtZero G) : AtZero (F * G) := by
  obtain ⟨_, hf⟩ := hF
  obtain ⟨_, hg⟩ := hG
  exact ⟨_, hf.mul hg⟩

private lemma AtZero.pow (hF : AtZero F) (n : ℕ) : AtZero (F ^ n) := by
  obtain ⟨_, hf⟩ := hF
  exact ⟨_, hf.pow n⟩

private lemma AtZero.subst [Finite τ] (hF : AtZero F)
    {U : σ → MvPowerSeries τ ℂ} (h : ∀ i, AtZero (U i))
    (h0 : ∀ i, constantCoeff (U i) = 0) : AtZero (MvPowerSeries.subst U F) := by
  obtain ⟨f, hf⟩ := hF
  unfold AtZero at h
  choose g hg using h
  have hc (i) : g i 0 = 0 := (hg i).constantCoeff.symm.trans (h0 i)
  have he : w∞.HasSeriesAt f (fun i => g i 0) F := by
    rw [show (fun i => g i 0) = 0 from funext hc]
    exact hf
  refine ⟨fun y => f (fun i => g i y), ?_⟩
  simpa only [hc, map_zero, sub_zero] using he.comp hg

private lemma atZero_eval (p : Polynomial (MvPowerSeries σ ℂ))
    (hp : ∀ i, AtZero (p.coeff i)) (a : ℂ) :
    AtZero ((p.map (rename (some : σ → Option σ)).toRingHom).eval (X none + C a)) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  apply atZero_sum
  intro i
  apply AtZero.mul _ (((atZero_X none).add (atZero_C a)).pow i)
  change AtZero (rename (some : σ → Option σ) (p.coeff i))
  rw [rename_eq_subst]
  exact (hp i).subst (fun j => atZero_X (some j)) (fun j => constantCoeff_X _)

end

/-- The coefficient of the new variable in the translated implicit equation
is the derivative evaluated at the constant root value. This supplies the
linear part of the implicit-function step of `trradius.tex`, lines 303–307. -/
theorem coeff_none_eval {σ : Type*} [Finite σ] (F : Polynomial (MvPowerSeries σ ℂ))
    (a : ℂ) :
    MvPowerSeries.coeff (Finsupp.single (none : Option σ) 1)
      ((F.map (MvPowerSeries.rename (some : σ → Option σ)).toRingHom).eval
        (MvPowerSeries.X none + MvPowerSeries.C a)) =
      (F.derivative.map (MvPowerSeries.constantCoeff (σ := σ))).eval a := by
  classical
  let ρ : MvPowerSeries σ ℂ →+* MvPowerSeries (Option σ) ℂ :=
    (MvPowerSeries.rename (some : σ → Option σ)).toRingHom
  let c₀ : MvPowerSeries σ ℂ →+* ℂ := constantCoeff
  let z : MvPowerSeries (Option σ) ℂ := X none + C a
  let k : Option σ →₀ ℕ := Finsupp.single none 1
  have hz₀ : constantCoeff z = a := by simp [z]
  have hk : k ≠ 0 := by simp [k]
  have hz₁ : MvPowerSeries.coeff k z = 1 := by
    unfold z
    rw [map_add, MvPowerSeries.coeff_C_of_ne_zero hk, add_zero]
    exact MvPowerSeries.coeff_index_single_self_X none
  have hρ : (constantCoeff (σ := Option σ) (R := ℂ)).comp ρ = c₀ :=
    RingHom.ext fun P => constantCoeff_rename (some : σ → Option σ) P
  have hconst (P : Polynomial (MvPowerSeries σ ℂ)) :
      constantCoeff (P.eval₂ ρ z) = P.eval₂ c₀ a := by
    rw [Polynomial.hom_eval₂, hρ, hz₀]
  have hrename (P : MvPowerSeries σ ℂ) : MvPowerSeries.coeff k (ρ P) = 0 := by
    change MvPowerSeries.coeff k (MvPowerSeries.rename (some : σ → Option σ) P) = 0
    apply MvPowerSeries.coeff_rename_eq_zero
    rintro ⟨d, hd⟩
    have hnone : (none : Option σ) ∉ Set.range (some : σ → Option σ) := by simp
    have hv := Finsupp.mapDomain_of_notMem_range d none hnone
    rw [hd] at hv
    have hu : k (none : Option σ) = 1 := Finsupp.single_eq_same
    exact one_ne_zero (hu.symm.trans hv)
  change MvPowerSeries.coeff k ((F.map ρ).eval z) = (F.derivative.map c₀).eval a
  simp only [Polynomial.eval_map]
  induction F using Polynomial.induction_on with
  | C P =>
    simp only [Polynomial.eval₂_C, Polynomial.derivative_C, Polynomial.eval₂_zero, hrename]
  | add P Q hp hq =>
    simp only [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial n P ih =>
    rw [pow_succ, ← mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
    rw [Polynomial.eval₂_mul_X, SAV.MultiDual.coeff_linear_mul, hconst, hz₁, hz₀, mul_one,
      ih, mul_comm a]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul_X, add_comm]

/-- The linear terms of the equation in the parameter variables, evaluated on `z`. -/
def linearPart {σ τ : Type*} [Fintype σ] (P : MvPowerSeries (Option σ) ℂ)
    (z : σ → MvPowerSeries τ ℂ) : MvPowerSeries τ ℂ :=
  ∑ i, C (coeff (Finsupp.single (some i) 1) P) * z i

/-- Keep each parameter and use the normalized equation as the final output. -/
def system {σ : Type*} [Fintype σ] (P : MvPowerSeries (Option σ) ℂ) (d : ℂ) :
    Option σ → MvPowerSeries (Option σ) ℂ
  | some i => X (some i)
  | none => C d⁻¹ * (P - linearPart P (fun i => X (some i)))

/-- The image of a formal root under the normalized system. -/
def rhs {σ : Type*} [Fintype σ] (P : MvPowerSeries (Option σ) ℂ) (d : ℂ) :
    Option σ → MvPowerSeries σ ℂ
  | some i => X i
  | none => C d⁻¹ * (0 - linearPart P X)

/-- Removing the parameter-linear terms and dividing by the simple-root derivative
makes the system tangent to the identity. See `trradius.tex`, lines 303–307. -/
theorem unipotent_system {σ : Type*} [Fintype σ] (P : MvPowerSeries (Option σ) ℂ) (d : ℂ)
    (h0 : constantCoeff P = 0) (hd : coeff (Finsupp.single none 1) P = d)
    (hne : d ≠ 0) : Unipotent (system P d) where
  cc i := by cases i <;> simp [system, linearPart, h0]
  lin i j := by
    classical
    cases i with
    | some i => rfl
    | none =>
      cases j with
      | none => simp [system, linearPart, coeff_index_single_X, hd, hne]
      | some j => simp [system, linearPart, coeff_index_single_X, mul_ite, Finset.sum_ite_eq]

/-- Apply the inverse of the normalized system to its image to recover the
formal root with zero constant coefficient. -/
theorem subst_revert_system {σ : Type*} [Fintype σ] (P : MvPowerSeries (Option σ) ℂ) (d : ℂ)
    (hu : Unipotent (system P d)) {Y : MvPowerSeries σ ℂ} (hY : constantCoeff Y = 0)
    (hP : subst (fun o => Option.elim o Y X) P = 0) :
    subst (rhs P d) (revert (system P d) none) = Y := by
  let a : Option σ → MvPowerSeries σ ℂ := fun o => Option.elim o Y X
  change subst a P = 0 at hP
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero (by
    intro o
    cases o <;> simp [a, hY])
  have he (o : Option σ) : subst a (system P d o) = rhs P d o := by
    cases o with
    | some i =>
      change subst a (X (some i)) = X i
      exact subst_X ha (some i)
    | none =>
      have hlin : subst a (linearPart P (fun i => X (some i))) = linearPart P X := by
        unfold linearPart
        rw [← substAlgHom_apply ha, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, substAlgHom_X, substAlgHom_apply, subst_C]
        rfl
      change subst a (C d⁻¹ * (P - linearPart P (fun i => X (some i)))) =
        C d⁻¹ * (0 - linearPart P X)
      rw [subst_mul ha, subst_C, subst_sub ha, hP, hlin]
  have h := subst_comp_subst_apply hu.hasSubst ha (revert (system P d) none)
  rw [hu.subst_revert_right, subst_X ha, funext he] at h
  exact h.symm

private lemma subst_translated {σ : Type*} [Finite σ]
    (F : Polynomial (MvPowerSeries σ ℂ)) (Y : MvPowerSeries σ ℂ) :
    subst (fun o => Option.elim o (Y - C (constantCoeff Y)) X)
      ((F.map (rename (some : σ → Option σ)).toRingHom).eval (X none + C (constantCoeff Y))) =
        F.eval Y := by
  let a : Option σ → MvPowerSeries σ ℂ := fun o => Option.elim o (Y - C (constantCoeff Y)) X
  have ha : HasSubst a := hasSubst_of_constantCoeff_zero (by intro i; cases i <;> simp [a])
  let ρ : MvPowerSeries σ ℂ →+* MvPowerSeries (Option σ) ℂ :=
    (rename (some : σ → Option σ)).toRingHom
  let φ : MvPowerSeries (Option σ) ℂ →+* MvPowerSeries σ ℂ :=
    (substAlgHom (R := ℂ) ha).toRingHom
  have hρ : φ.comp ρ = RingHom.id _ := by
    refine RingHom.ext fun p => ?_
    change substAlgHom ha (rename (some : σ → Option σ) p) = p
    rw [substAlgHom_apply, rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) ha]
    simp only [Function.comp_apply, subst_X ha]
    exact congrFun (subst_self (σ := σ) (R := ℂ)) p
  have hφ : φ (X none + C (constantCoeff Y)) = Y := by
    change substAlgHom ha _ = _
    rw [substAlgHom_apply, subst_add ha, subst_X ha, subst_C]
    exact sub_add_cancel _ _
  rw [Polynomial.eval_map, ← substAlgHom_apply ha]
  change φ (F.eval₂ ρ (X none + C (constantCoeff Y))) = _
  rw [Polynomial.hom_eval₂, hρ, hφ]
  rfl

private lemma atZero_linearPart {σ τ : Type*} [Fintype σ] [Finite τ]
    (P : MvPowerSeries (Option σ) ℂ) (f : σ → τ) :
    AtZero (linearPart P (fun i => X (f i))) :=
  atZero_sum _ fun i => (atZero_C _).mul (atZero_X (f i))

private lemma atZero_root {σ : Type*} [Fintype σ] {P : MvPowerSeries (Option σ) ℂ}
    (hc : AtZero P) {Y : MvPowerSeries σ ℂ} (hY : constantCoeff Y = 0)
    (hP : subst (fun o => Option.elim o Y X) P = 0)
    (hd : coeff (Finsupp.single none 1) P ≠ 0) : AtZero Y := by
  have h0 : constantCoeff P = 0 := by
    have hz : ∀ o : Option σ, constantCoeff (Option.elim o Y X) = 0 := by
      intro i
      cases i <;> simp [hY]
    have ha := hasSubst_of_constantCoeff_zero hz
    have h := constantCoeff_subst_eq_zero ha hz
      (f := P - C (constantCoeff P)) (by simp)
    simpa [subst_sub ha, hP, subst_C] using h
  let d := coeff (Finsupp.single none 1) P
  have hu := unipotent_system P d h0 rfl hd
  have hs : ∀ i, AtZero (system P d i) := by
    rintro (_ | i)
    · exact (atZero_C _).mul (hc.sub (atZero_linearPart P some))
    · exact atZero_X (some i)
  have hr : ∀ i, AtZero (rhs P d i) := by
    rintro (_ | i)
    · have hzero : AtZero (0 : MvPowerSeries σ ℂ) := ⟨_, w∞.hasSeriesAt_zero 0⟩
      exact (atZero_C _).mul (hzero.sub (atZero_linearPart P id))
    · exact atZero_X i
  rw [← subst_revert_system P d hu hY hP]
  exact (atZero_revert hu hs none).subst hr (by intro i; cases i <;> simp [rhs, linearPart])

end SimpleRoot

open SimpleRoot

/-- A formal root of a polynomial with convergent coefficients converges
when the derivative at the root has nonzero constant term. -/
theorem IsConvergent.of_simpleRoot {σ : Type*} [Finite σ]
    {F : Polynomial (MvPowerSeries σ ℂ)} (hF : ∀ k, (∃ C R : ℝ, 0 < R ∧ ∀ n,
        ‖MvPowerSeries.coeff n (F.coeff k)‖ ≤ C * R ^ Finsupp.degree n))
    {Y : MvPowerSeries σ ℂ} (hY : F.eval Y = 0)
    (hd : constantCoeff (F.derivative.eval Y) ≠ 0) : (∃ C R : ℝ, 0 < R ∧ ∀ n,
        ‖MvPowerSeries.coeff n Y‖ ≤ C * R ^ Finsupp.degree n) := by
  classical
  let _ := Fintype.ofFinite σ
  have h := atZero_eval F (fun i => atZero_iff.mpr (hF i)) (constantCoeff Y)
  have hd' : coeff (Finsupp.single (none : Option σ) 1)
      ((F.map (rename (some : σ → Option σ)).toRingHom).eval
        (X none + C (constantCoeff Y))) ≠ 0 := by
    rw [coeff_none_eval, Polynomial.eval_map_apply]
    exact hd
  have hroot := atZero_root h (Y := Y - C (constantCoeff Y)) (by simp)
    ((subst_translated F Y).trans hY) hd'
  apply atZero_iff.mp
  simpa only [sub_add_cancel] using hroot.add (atZero_C (constantCoeff Y))

end SectionConjecture.LogBound.Analytic
