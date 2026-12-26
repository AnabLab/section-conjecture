import Mathlib.Algebra.Group.Fin.Tuple
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Homeomorph.Lemmas
import OAI.AlgebraicGeometry.PlaneCurves.ProjectiveTopology

/-!
# Normalization of the split nodal Legendre cubic

This file proves the complex-point normalization in C2.16b of the plan on issue #2721,
as specified in issue #3216: the projective cubic `y² z = x² (x - z)` over `ℂ` is the Riemann
sphere with `i` and `-i` identified, through `z ↦ [z² + 1 : (z² + 1) z : 1]`, `∞ ↦ [0 : 1 : 0]`.

The parametrization is continuous, also at `∞`, where it is rewritten in the coordinate `1 / z`.
It is onto the cubic, and its only coincidence is that of `i` and `-i`. So it induces a continuous
bijection from a compact space to the cubic, which is Hausdorff because the projective plane is
(`OAI.AlgebraicGeometry.PlaneCurves.ProjectiveTopology`).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.LegendreScale

open scoped LinearAlgebra.Projectivization OnePoint

namespace CubicNormalization

open Filter Topology

/-- The equation of the cubic, on triples. -/
def Eqn (v : Fin 3 → ℂ) : Prop :=
  v 1 ^ 2 * v 2 = v 0 ^ 2 * (v 0 - v 2)

/-- The equation of the cubic is homogeneous, so it can be checked on any representative. -/
theorem eqn_rep_mk (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    Eqn (Projectivization.mk ℂ v hv).rep ↔ Eqn v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ha]
  have h3 : (a : ℂ) ^ 3 ≠ 0 := pow_ne_zero 3 a.ne_zero
  simp only [Eqn, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  constructor
  · intro h
    apply mul_left_cancel₀ h3
    linear_combination h
  · intro h
    linear_combination (a : ℂ) ^ 3 * h

/-- The affine parametrization of the cubic, on nonzero triples. -/
def affineLift (z : ℂ) : {v : Fin 3 → ℂ // v ≠ 0} :=
  ⟨![z ^ 2 + 1, (z ^ 2 + 1) * z, 1], by simp⟩

/-- The parametrization in the coordinate `u = 1 / z` at infinity, on nonzero triples. -/
def inftyLift (u : ℂ) : {v : Fin 3 → ℂ // v ≠ 0} :=
  ⟨![u * (1 + u ^ 2), 1 + u ^ 2, u ^ 3], fun h => by
    have h1 : 1 + u ^ 2 = 0 := congrFun h 1
    have h2 : u ^ 3 = 0 := congrFun h 2
    have hu : u = 0 := pow_eq_zero_iff (by norm_num) |>.mp h2
    simp [hu] at h1⟩

/-- The affine lift is continuous. -/
theorem continuous_affineLift : Continuous affineLift := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i <;> simp <;> fun_prop

/-- The lift at infinity is continuous. -/
theorem continuous_inftyLift : Continuous inftyLift := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i <;> simp <;> fun_prop

/-- The two lifts define the same projective point where both make sense. -/
theorem mk'_inftyLift_inv {z : ℂ} (hz : z ≠ 0) :
    Projectivization.mk' ℂ (inftyLift z⁻¹) = Projectivization.mk' ℂ (affineLift z) := by
  rw [OAI.Nagata.Workers.W11.projectivization_mk'_eq_iff_minors]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [inftyLift, affineLift] <;> field_simp

/-- The parametrization of the cubic by the Riemann sphere. -/
def param (z : OnePoint ℂ) : ℙ ℂ (Fin 3 → ℂ) :=
  z.elim (Projectivization.mk ℂ ![0, 1, 0] (by simp))
    fun z => Projectivization.mk' ℂ (affineLift z)

/-- The parametrization is continuous. -/
theorem continuous_param : Continuous param := by
  have hmk := OAI.Nagata.W21.continuous_projectivization_mk' ℂ (Fin 3 → ℂ)
  rw [OnePoint.continuous_iff]
  refine ⟨?_, hmk.comp continuous_affineLift⟩
  have h0 : Projectivization.mk' ℂ (inftyLift 0) = param ∞ := by
    change Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _
    congr 1
    simp
  have h1 : Tendsto (fun u => Projectivization.mk' ℂ (inftyLift u)) (𝓝 0) (𝓝 (param ∞)) :=
    h0 ▸ (hmk.comp continuous_inftyLift).tendsto 0
  rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
  refine (h1.comp tendsto_inv₀_cobounded).congr' ?_
  filter_upwards [Bornology.eventually_ne_cobounded (0 : ℂ)] with z hz
  exact mk'_inftyLift_inv hz

/-- The parametrization takes its values in the cubic. -/
theorem eqn_param (z : OnePoint ℂ) : Eqn (param z).rep := by
  induction z using OnePoint.rec with
  | infty => exact (eqn_rep_mk _ _).mpr (by simp [Eqn])
  | coe z =>
    refine (eqn_rep_mk _ _).mpr ?_
    simp only [Eqn, Matrix.cons_val]
    ring

/-- The parametrization is onto the cubic. -/
theorem exists_param_eq (p : ℙ ℂ (Fin 3 → ℂ)) (hp : Eqn p.rep) : ∃ z, param z = p := by
  have key : ∀ z : ℂ, (∀ i j, (affineLift z).val i * p.rep j = (affineLift z).val j * p.rep i) →
      param z = p := by
    intro z hz
    rw [← p.mk_rep]
    exact (OAI.Nagata.Workers.W11.projectivization_mk'_eq_iff_minors
      (affineLift z) ⟨p.rep, p.rep_nonzero⟩).mpr hz
  unfold Eqn at hp
  by_cases hx : p.rep 0 = 0
  · have h : p.rep 1 = 0 ∨ p.rep 2 = 0 := by simpa [hx] using hp
    rcases h with h | h
    · refine ⟨(Complex.I : ℂ), key _ fun i j => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [affineLift, hx, h]
    · refine ⟨∞, ?_⟩
      rw [← p.mk_rep]
      refine (OAI.Nagata.Workers.W11.projectivization_mk'_eq_iff_minors
        ⟨![0, 1, 0], by simp⟩ ⟨p.rep, p.rep_nonzero⟩).mpr fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [hx, h]
  · have h : (p.rep 1 / p.rep 0) ^ 2 * p.rep 2 = p.rep 0 - p.rep 2 := by
      field_simp
      linear_combination hp
    have h' : p.rep 1 / p.rep 0 * p.rep 0 = p.rep 1 := div_mul_cancel₀ _ hx
    refine ⟨((p.rep 1 / p.rep 0 : ℂ) : OnePoint ℂ), key _ ?_⟩
    generalize p.rep 1 / p.rep 0 = z at h h'
    have a01 : (z ^ 2 + 1) * p.rep 1 = (z ^ 2 + 1) * z * p.rep 0 := by
      linear_combination -(z ^ 2 + 1) * h'
    have a02 : (z ^ 2 + 1) * p.rep 2 = 1 * p.rep 0 := by linear_combination h
    have a12 : (z ^ 2 + 1) * z * p.rep 2 = 1 * p.rep 1 := by
      linear_combination z * h + h'
    intro i j
    fin_cases i <;> fin_cases j
    exacts [rfl, a01, a02, a01.symm, rfl, a12, a02.symm, a12.symm, rfl]

/-- The parametrization separates the affine points from the point at infinity. -/
theorem param_coe_ne_infty (z : ℂ) : param z ≠ param ∞ := by
  intro h
  have := (OAI.Nagata.Workers.W11.projectivization_mk'_eq_iff_minors
    (affineLift z) ⟨![0, 1, 0], by simp⟩).mp h 1 2
  simp [affineLift] at this

/-- Two affine parameters with the same image are equal or are `i` and `-i`. -/
theorem eq_or_of_param_coe_eq {z w : ℂ} (h : param z = param w) :
    z = w ∨ (z = Complex.I ∧ w = -Complex.I) ∨ (w = Complex.I ∧ z = -Complex.I) := by
  have hm := (OAI.Nagata.Workers.W11.projectivization_mk'_eq_iff_minors
    (affineLift z) (affineLift w)).mp h
  have h02 : (z ^ 2 + 1) * 1 = 1 * (w ^ 2 + 1) := hm 0 2
  have h12 : (z ^ 2 + 1) * z * 1 = 1 * ((w ^ 2 + 1) * w) := hm 1 2
  have hI := Complex.I_sq
  by_cases hzw : z = w
  · exact Or.inl hzw
  · right
    have h1 : z ^ 2 + 1 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hzw)
      linear_combination h12 - w * h02
    have hs : z = -w := by
      apply eq_neg_of_add_eq_zero_left
      apply mul_left_cancel₀ (sub_ne_zero.mpr hzw)
      linear_combination h02
    have hz : z = Complex.I ∨ z = -Complex.I := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      linear_combination h1 - hI
    rcases hz with hz | hz
    · exact Or.inl ⟨hz, by rw [← hz, hs, neg_neg]⟩
    · exact Or.inr ⟨by rw [← neg_neg w, ← hs, hz, neg_neg], hz⟩

/-- The two points above the node have the same image. -/
theorem param_I : param (Complex.I : ℂ) = param ((-Complex.I : ℂ) : OnePoint ℂ) := by
  change Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _
  congr 1
  simp

/-- The relation that identifies the two points `i` and `-i` above the node. -/
def Rel (z w : OnePoint ℂ) : Prop :=
  z = OnePoint.some Complex.I ∧ w = OnePoint.some (-Complex.I)

/-- The map from the pinched sphere to the cubic. -/
def descended : Quot Rel → {p : ℙ ℂ (Fin 3 → ℂ) // Eqn p.rep} :=
  Quot.lift (fun z => ⟨param z, eqn_param z⟩) (by
    rintro _ _ ⟨rfl, rfl⟩
    exact Subtype.ext param_I)

/-- The map from the pinched sphere to the cubic is continuous. -/
theorem continuous_descended : Continuous descended :=
  isQuotientMap_quot_mk.continuous_iff.mpr (continuous_param.subtype_mk eqn_param)

/-- The map from the pinched sphere to the cubic is bijective. -/
theorem bijective_descended : Function.Bijective descended := by
  constructor
  · rintro ⟨z⟩ ⟨w⟩ h
    replace h : param z = param w := congrArg Subtype.val h
    induction z using OnePoint.rec with
    | infty =>
      induction w using OnePoint.rec with
      | infty => rfl
      | coe w => exact absurd h.symm (param_coe_ne_infty w)
    | coe z =>
      induction w using OnePoint.rec with
      | infty => exact absurd h (param_coe_ne_infty z)
      | coe w =>
        rcases eq_or_of_param_coe_eq h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Quot.sound ⟨rfl, rfl⟩
        · exact (Quot.sound ⟨rfl, rfl⟩).symm
  · rintro ⟨p, hp⟩
    obtain ⟨z, hz⟩ := exists_param_eq p hp
    exact ⟨Quot.mk _ z, Subtype.ext hz⟩

/-- The homeomorphism from the pinched sphere to the cubic. -/
def homeo : Quot Rel ≃ₜ {p : ℙ ℂ (Fin 3 → ℂ) // Eqn p.rep} :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_descended)
    continuous_descended

end CubicNormalization

/-- The complex projective Legendre cubic at zero is the Riemann sphere
with the two points above the node identified. The ambient projective plane
has the quotient topology from nonzero triples. -/
theorem cubic_normalization :
    letI : TopologicalSpace (ℙ ℂ (Fin 3 → ℂ)) :=
      .coinduced (Projectivization.mk' ℂ (V := Fin 3 → ℂ)) inferInstance
    let C := {p : ℙ ℂ (Fin 3 → ℂ) //
      p.rep 1 ^ 2 * p.rep 2 = p.rep 0 ^ 2 * (p.rep 0 - p.rep 2)}
    let R : OnePoint ℂ → OnePoint ℂ → Prop :=
      fun z w => z = OnePoint.some Complex.I ∧ w = OnePoint.some (-Complex.I)
    ∃ h : Quot R ≃ₜ C,
      (∀ z : ℂ, (h (Quot.mk R ↑z)).val =
        Projectivization.mk ℂ ![z ^ 2 + 1, (z ^ 2 + 1) * z, 1] (by simp)) ∧
      (h (Quot.mk R ∞)).val = Projectivization.mk ℂ ![0, 1, 0] (by simp) := by
  exact ⟨CubicNormalization.homeo, fun _ => rfl, rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.LegendreScale
