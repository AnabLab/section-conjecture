import Mathlib.Analysis.InnerProductSpace.Calculus
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import SectionConjecture.Standard.Projective
import SectionConjecture.LogBound.PeriodBoxes.Perturbation

/-!
# Smooth metrics for the excluded divisors

Trmark 95–119 and 437–448, addendum Proposition 41, Step 1.
Shrink a given Zariski neighbourhood by taking the nonvanishing
locus of a section of a globally generated ample power. Equip that
power with the metric defined by a finite generating family. In any
local frame the weight is smooth, including at the zeros of the
section. Clearing poles by a power of that same section gives the
exponential bound on the whole trace domain.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodBoxes

noncomputable section

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence
open Vertical AGp Topology Filter Trace TraceRows

variable {F : Type} [Field F] {A : AbVar F} {g : ℕ}

/-- A principal affine neighbourhood of the identity, together with
a finite family generating the line bundle of its defining section. -/
structure Cut (A : AbVar F) where
  L : (model A).alg.X.Line
  s : (model A).alg.X.Raw
  reg : L.Reg s
  affine : IsAffineOpen ((model A).alg.X.unitOpen s)
  avoids : (0 : (model A).ratPt).val.support ∈ (model A).alg.X.unitOpen s
  I : Type
  [finite : Fintype I]
  v : I → (model A).alg.X.Raw
  generates : L.Generates v

attribute [local instance] Cut.finite

namespace Cut

variable (e : Cut A)

/-- The open surviving the cut. -/
def locus : (model A).alg.X.Opens := (model A).alg.X.unitOpen e.s

/-- Choose the cut over the ground field inside any prescribed
open containing the identity. -/
theorem exists_le {U : (model A).alg.X.Opens} (hU : (0 : (model A).ratPt).val.support ∈ U) :
    ∃ e : Cut A, e.locus ≤ U := by
  classical
  have : IsProjective (model A).alg.π := Standard.AbVar.isProjective A
  obtain ⟨L, hL⟩ := IsProjective.exists_isAmple (model A).alg.π
  have := hL.compactSpace
  obtain ⟨V, hx, ha, hi, he⟩ := hL.exists_eventually_unitOpen 1 hU
  obtain ⟨n, ⟨s, hs, h⟩, hg⟩ := (he.and hL.eventually_globallyGenerated).exists
  obtain ⟨I, hI, v, hv⟩ := hg.exists_generates
  rw [mul_one] at hs
  subst V
  let := Fintype.ofFinite I
  exact ⟨⟨L ^ n, s, hs, ha, hx, I, v, hv⟩, hi⟩

/-- The squared length of the vector of generating sections, in
the pointwise coordinates for raw sections. -/
def energy (x : (model A).alg.X.pt ℂ) : ℝ := ∑ i, ‖x.eval (e.v i)‖ ^ 2

theorem energy_pos (x : (model A).alg.X.pt ℂ) : 0 < e.energy x := by
  obtain ⟨i, hi⟩ := e.generates.exists_isUnit x.support
  have hn := norm_pos_iff.mpr ((x.eval_ne_zero_iff _).mpr hi)
  exact lt_of_lt_of_le (pow_pos hn 2) (Finset.single_le_sum
    (f := fun j => ‖x.eval (e.v j)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

/-- Norm on the n-th power of the line bundle. -/
def size (n : ℕ) (t : (model A).alg.X.Raw) (x : (model A).alg.X.pt ℂ) : ℝ :=
  ‖x.eval t‖ * Real.exp (n * (-Real.log (e.energy x) / 2))

/-- Dividing by a local frame cancels in the norm. This is an
identity of evaluations and does not require global regularity of
the chosen raw frame. -/
private theorem local_size (n : ℕ) (t : (model A).alg.X.Raw) (x : (model A).alg.X.pt ℂ)
    (u : (model A).alg.X.Rawˣ) :
    e.size n t x =
      ‖x.eval (u.val ^ n * t)‖ *
        Real.exp (n * (-Real.log (∑ i, ‖x.eval (u.val * e.v i)‖ ^ 2) / 2)) := by
  have hu : 0 < ‖x.eval u.val‖ := norm_pos_iff.mpr (u.isUnit.map x.eval).ne_zero
  have he : ∑ i, ‖x.eval (u.val * e.v i)‖ ^ 2 = ‖x.eval u.val‖ ^ 2 * e.energy x := by
    simp only [energy, Finset.mul_sum, map_mul, norm_mul, mul_pow]
  rw [he, Real.log_mul (pow_pos hu 2).ne' (e.energy_pos x).ne', Real.log_pow,
    map_mul, map_pow, norm_mul, norm_pow, size]
  rw [show (n : ℝ) * (-((2 : ℕ) * Real.log ‖x.eval u.val‖ + Real.log (e.energy x)) / 2) =
    -(n * Real.log ‖x.eval u.val‖) + n * (-Real.log (e.energy x) / 2) by push_cast; ring,
    Real.exp_add, Real.exp_neg, Real.exp_nat_mul (Real.log ‖x.eval u.val‖), Real.exp_log hu]
  field_simp

variable [Algebra F ℂ] (q : Origin A g)

private theorem analytic_raw (x : Space g) (t : (model A).alg.X.Raw)
    (ht : (model A).alg.X.RegAt ((model A).exp (base F ℂ) (q.lie x)).val.support t) :
    AnalyticAt ℂ (fun z => ((model A).exp (base F ℂ) (q.lie z)).val.eval t) x := by
  let := AGp.ExpTheory.assembled
  exact (AGp.analyticAt_exp (q.lie x) t ht).comp (q.lie.toContinuousLinearEquiv.analyticAt x)

/-- Smooth local formula for every regular section of every power.
The same frame is used for all the generating sections. -/
theorem chart (n : ℕ) {t : (model A).alg.X.Raw} (ht : (e.L ^ n).Reg t) (x : Space g) :
    ∃ (f : Space g → ℂ) (w : Space g → ℝ),
      AnalyticAt ℂ f x ∧ ContDiffAt ℝ 2 w x ∧
      ∀ᶠ z in 𝓝 x, e.size n t ((model A).exp (base F ℂ) (q.lie z)).val =
        ‖f z‖ * Real.exp (w z) := by
  let P (z : Space g) := ((model A).exp (base F ℂ) (q.lie z)).val
  obtain ⟨u, hu⟩ := e.L.exists_frame' (P x).support
  let v := u⁻¹
  let a (i : e.I) (z : Space g) := (P z).eval (v.val * e.v i)
  have ha (i : e.I) : AnalyticAt ℂ (a i) x :=
    analytic_raw q x _ (hu.frame_iff'.mp (e.generates.reg i _))
  have hD : ContDiffAt ℝ 2 (fun z => ∑ i, ‖a i z‖ ^ 2) x :=
    ContDiffAt.sum fun i _ => ((ha i).contDiffAt.restrict_scalars ℝ).norm_sq ℂ
  have hp : 0 < ∑ i, ‖a i x‖ ^ 2 := by
    simp only [a, map_mul, norm_mul, mul_pow, ← Finset.mul_sum]
    exact mul_pos (pow_pos (norm_pos_iff.mpr (v.isUnit.map (P x).eval).ne_zero) _) (e.energy_pos _)
  refine ⟨fun z => (P z).eval (v.val ^ n * t),
    fun z => n * (-Real.log (∑ i, ‖a i z‖ ^ 2) / 2), ?_,
    contDiffAt_const.mul ((hD.log hp.ne').neg.div_const _),
    Eventually.of_forall fun z => e.local_size n t (P z) v⟩
  have hv : (e.L ^ n).RegAt (P x).support (u ^ n : (model A).alg.X.Rawˣ).val := hu.pow n
  exact analytic_raw q x _ (by simpa [v] using hv.frame_iff'.mp (ht _))

/-- The actual norm of the section cutting out the affine open. -/
def metric (x : (model A).pt (base F ℂ)) := e.size 1 e.s x.val

theorem positive_iff (x : (model A).pt (base F ℂ)) :
    0 < e.metric x ↔ x.val.support ∈ e.locus := by
  rw [metric, size, mul_pos_iff_of_pos_right (Real.exp_pos _), norm_pos_iff,
    x.val.eval_ne_zero_iff, ← (e.reg _).mem_unitOpen]
  rfl

theorem zero : 0 < e.metric (0 : (model A).pt (base F ℂ)) := by
  rw [e.positive_iff, AGp.support_zero_pt]
  exact e.avoids

omit [Algebra F ℂ] in
/-- Regular functions on the affine cut have only a bounded order
of pole along its complement. -/
theorem clear {t : (model A).alg.X.Raw} (ht : (model A).alg.X.RegOn e.locus t) :
    ∃ (n : ℕ) (w : (model A).alg.X.Raw), (e.L ^ n).Reg w ∧
      ∀ x ∈ e.locus, w x = e.s x ^ n * t x := by
  have : IsProjective (model A).alg.π := Standard.AbVar.isProjective A
  obtain ⟨L, hL⟩ := IsProjective.exists_isAmple (model A).alg.π
  have := hL.compactSpace
  have := hL.isSeparated
  obtain ⟨n, w, hw, he, _⟩ := (e.reg.eventually_extend_func ht).exists
  exact ⟨n, w, hw, he⟩

/-- A regular section of any fixed power is bounded in its metric.
A period cell suffices for taking the supremum. -/
theorem bounded (n : ℕ) {t : (model A).alg.X.Raw} (ht : (e.L ^ n).Reg t) :
    ∃ R : ℝ, ∀ z, e.size n t ((model A).exp (base F ℂ) (q.lie z)).val ≤ R := by
  let f (z : Space g) := e.size n t ((model A).exp (base F ℂ) (q.lie z)).val
  have hd : (model A).dim = g := by
    rw [← (model A).finrank_lie_eq (base F ℂ), ← q.lie.finrank_eq]
    simp [Space]
  obtain ⟨c⟩ := available (A := A) (a := g) (by rw [model_dimension, hd])
  obtain ⟨B, hb⟩ := c.periods q.lie
  have hn : SectionNorm B f := by
    refine ⟨fun m z => ?_, e.chart q n ht⟩
    have hp : project B (z + Trace.period B m) = project B z := by
      funext j
      have hm : ((m j : ℝ) : AddCircle (1 : ℝ)) = 0 :=
        (AddCircle.coe_eq_zero_iff _).mpr ⟨m j, by simp⟩
      simp only [project, Trace.period, map_add, B.symm_apply_apply, Pi.add_apply,
        AddCircle.coe_add, hm, add_zero]
    unfold f
    rw [← hb, hp, hb]
  obtain ⟨D, hD, hd⟩ := SectionNorm.cell B
  obtain ⟨R, hr⟩ := hD.bddAbove_image hn.continuous.continuousOn
  refine ⟨R, fun z => ?_⟩
  obtain ⟨y, hy, m, rfl⟩ := hd z
  exact (hn.periodic m y).trans_le (hr (Set.mem_image_of_mem f hy))

private theorem estimate {R m b L : ℝ} (n : ℕ) (hm : 0 < m)
    (h : b * m ^ n ≤ R) (hl : -Real.log m < L) (hL : 0 ≤ L) :
    b ≤ Real.exp ((1 + max R 0 + n) * (1 + L)) := by
  let C := 1 + max R 0 + n
  have hC : (n : ℝ) ≤ C := le_add_of_nonneg_left (by positivity)
  have hr : R ≤ Real.exp C := by
    have h₀ : R ≤ max R 0 := le_max_left _ _
    exact le_trans (by unfold C; linarith [Nat.cast_nonneg (α := ℝ) n]) (Real.add_one_le_exp C)
  have hi : (m ^ n)⁻¹ ≤ Real.exp (C * L) := by
    rw [show (m ^ n)⁻¹ = Real.exp (n * -Real.log m) by
      rw [mul_neg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm]]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hC hL))
  calc
    b = b * m ^ n * (m ^ n)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hm.ne'), mul_one]
    _ ≤ Real.exp C * Real.exp (C * L) :=
      mul_le_mul (h.trans hr) hi (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; unfold C; ring_nf

/-- Trmark 443–448, the bound downstairs. The constant may depend
on the regular function and the cut, but works at every level. -/
theorem regular_le {t : (model A).alg.X.Raw}
    (ht : (model A).alg.X.RegOn e.locus t) :
    ∃ C > (0 : ℝ), ∀ L ≥ (0 : ℝ), ∀ z,
      let p := (model A).exp (base F ℂ) (q.lie z)
      0 < e.metric p → -Real.log (e.metric p) < L →
      ‖p.val.eval t‖ ≤ Real.exp (C * (1 + L)) := by
  obtain ⟨n, w, hw, he⟩ := e.clear ht
  obtain ⟨R, hr⟩ := e.bounded q n hw
  refine ⟨1 + max R 0 + n, by positivity, fun L hL z => ?_⟩
  intro p hp hl
  apply estimate n hp _ hl hL
  have hw' : p.val.eval w = p.val.eval (e.s ^ n * t) :=
    p.val.eval_congr (he _ ((e.positive_iff p).mp hp))
  apply le_trans _ (hr z)
  change ‖p.val.eval t‖ * e.metric p ^ n ≤ e.size n w p.val
  rw [metric, size, size, hw', map_mul, map_pow, norm_mul, norm_pow, Nat.cast_one, one_mul,
    mul_pow, Real.exp_nat_mul]
  exact le_of_eq (by ring)

variable {ι : Type*} (V : ι → Cut A)

/-- The finite family of excluded divisors with the one ground
perturbation chart used at all their conjugates. -/
def divisors (hg : 0 < g) : Divisors A g ι :=
  q.divisors hg (fun i => (V i).metric) (fun i => (V i).zero)
    (fun i => (V i).chart q 1 (by simpa using (V i).reg))

variable [Fintype ι] (hg : 0 < g) (c : Coordinates A (2 * g))

/-- The common region lies inside each affine cut and therefore
inside every prescribed neighbourhood that contains the cut. -/
theorem inside {L : ℝ} {z : Space g}
    (hz : z ∈ ((divisors q V hg).sections c).region.domain L) (i : ι) :
    ((model A).exp (base F ℂ) (q.lie z)).val.support ∈ (V i).locus :=
  ((V i).positive_iff _).mp (((divisors q V hg).domain c hz i).1)

/-- One bound on the common domain for each function on any of
the original opens, before the trace level is chosen. -/
theorem domain_le (i : ι) {U : (model A).alg.X.Opens} (hi : (V i).locus ≤ U)
    {t : (model A).alg.X.Raw} (ht : (model A).alg.X.RegOn U t) :
    ∃ C > (0 : ℝ), ∀ (c : Coordinates A (2 * g)) (L : ℝ), 0 ≤ L →
      ∀ z ∈ ((divisors q V hg).sections c).region.domain L,
      ‖((model A).exp (base F ℂ) (q.lie z)).val.eval t‖ ≤ Real.exp (C * (1 + L)) := by
  obtain ⟨C, hC, h⟩ := (V i).regular_le q (t := t) (fun x hx => ht x (hi hx))
  refine ⟨C, hC, fun c L hL z hz => ?_⟩
  obtain ⟨hp, hl⟩ := (divisors q V hg).domain c hz i
  exact h L hL z hp hl

end Cut
end
end SectionConjecture.LogBound.PeriodBoxes
