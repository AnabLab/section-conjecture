import SectionConjecture.LogBound.PlaneAnchor.PlaneChart

/-!
# Evaluation on the punctured chart with free coordinates zero

Every regular function here has a single numerator and two fixed denominator
exponents. Only the base point and time vary in the continuity argument.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Face

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport MvPolynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}

/-- Evaluate at a point of the base, time w, and zero in every free slot. -/
def evalTime (u : S.H.Pt) (w : ℂ) : MvPolynomial (Option τ) S.A →+* ℂ :=
  eval₂Hom u.toRingHom (splice (fun _ => 0) w)

lemma evalTime_apply (u : S.H.Pt) (w : ℂ) (f : MvPolynomial (Option τ) S.A) :
    evalTime u w f = eval₂ u.toRingHom (splice (fun _ => 0) w) f := rfl

@[simp] lemma evalTime_C (u : S.H.Pt) (w : ℂ) (a : S.A) :
    evalTime (τ := τ) u w (C a) = u a := eval₂_C ..

@[simp] lemma evalTime_X (u : S.H.Pt) (w : ℂ) (i : Option τ) :
    evalTime u w (X i) = splice (fun _ => 0) w i := eval₂_X ..

variable (P : PlaneChart S z F) (u : S.H.Pt) (w : ℂ) (hw : w ≠ 0) (hF : evalTime u w F ≠ 0)

include hw hF in
private lemma exists_timePoint :
    ∃ k : P.star.U.H.Pt, ∀ f, k (P.star.loc.ψ (P.p f)) = evalTime u w f := by
  let := P.p.toRingHom.toAlgebra
  have := P.away
  let q : P.Y.A →+* ℂ := IsLocalization.Away.lift F hF.isUnit
  have hq (f) : q (P.p f) = evalTime u w f := IsLocalization.Away.lift_eq F hF.isUnit f
  have comm (r : E) : q (algebraMap E P.Y.A r) = algebraMap E ℂ r := by
    rw [← P.p.commutes, hq, IsScalarTower.algebraMap_apply E S.A (MvPolynomial (Option τ) S.A)]
    exact (evalTime_C u w _).trans (u.commutes' r)
  let y : P.Y.H.Pt := ⟨q, comm⟩
  have hy : y ∈ Set.range P.star.loc.pt := by
    rw [P.star.range_pt]
    change q (P.p (X none)) ≠ 0
    rw [hq, evalTime_X]
    exact hw
  obtain ⟨k, hk⟩ := hy
  refine ⟨k, fun f => ?_⟩
  exact (congrArg (fun y : P.Y.H.Pt => y (P.p f)) hk).trans (hq f)

/-- The point on the localized chart determined by the base and nonzero time. -/
def timePoint : P.star.U.H.Pt := (exists_timePoint P u w hw hF).choose

lemma timePoint_apply (f : MvPolynomial (Option τ) S.A) :
    timePoint P u w hw hF (P.star.loc.ψ (P.p f)) = evalTime u w f :=
  (exists_timePoint P u w hw hF).choose_spec f

lemma timePoint_unique (k : P.star.U.H.Pt)
    (hk : ∀ f, k (P.star.loc.ψ (P.p f)) = evalTime u w f) :
    k = timePoint P u w hw hF := by
  apply P.star.inj
  let := P.p.toRingHom.toAlgebra
  have := P.away
  suffices (P.star.loc.pt k).toRingHom =
      (P.star.loc.pt (timePoint P u w hw hF)).toRingHom from
    Sol.ext (RingHom.congr_fun this)
  apply IsLocalization.ringHom_ext (Submonoid.powers F)
  exact RingHom.ext fun f => (hk f).trans (timePoint_apply P u w hw hF f).symm

/-- Denominators on both principal opens can be chosen before evaluation. -/
lemma timePoint_fraction (a : P.star.U.A) :
    ∃ (f : MvPolynomial (Option τ) S.A) (i j : ℕ), ∀ (u : S.H.Pt) (w : ℂ)
        (hw : w ≠ 0) (hF : evalTime u w F ≠ 0),
      timePoint P u w hw hF a = evalTime u w f * (evalTime u w F)⁻¹ ^ i * w⁻¹ ^ j := by
  let := P.star.loc.ψ.toAlgebra
  have := P.star.inlet.away
  obtain ⟨j, b, hb⟩ := IsLocalization.Away.surj (P.p (X none)) a
  change a * P.star.loc.ψ (P.p (X none)) ^ j = P.star.loc.ψ b at hb
  let := P.p.toRingHom.toAlgebra
  have := P.away
  obtain ⟨i, f, hf⟩ := IsLocalization.Away.surj F b
  change b * P.p F ^ i = P.p f at hf
  have clear : a * P.star.loc.ψ (P.p (X none)) ^ j * P.star.loc.ψ (P.p F) ^ i =
      P.star.loc.ψ (P.p f) := by rw [hb, ← map_pow, ← map_mul, hf]
  refine ⟨f, i, j, fun u w hw hF => ?_⟩
  have hc := congrArg (timePoint P u w hw hF) clear
  simp only [map_mul, map_pow] at hc
  rw [timePoint_apply P u w hw hF (X none), timePoint_apply P u w hw hF F,
    timePoint_apply P u w hw hF f, evalTime_X] at hc
  rw [inv_pow, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
    eq_div_iff (pow_ne_zero _ hw), eq_div_iff (pow_ne_zero _ hF)]
  exact hc

variable {T : Type*} [TopologicalSpace T] {b : T → S.H.Pt} {v : T → ℂ}

lemma continuous_evalTime (hb : Continuous b) (hv : Continuous v)
    (f : MvPolynomial (Option τ) S.A) : Continuous (fun t => evalTime (b t) (v t) f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [evalTime_C]
    exact (Sol.continuous_apply a).comp hb
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul, evalTime_X]
    apply hf.mul
    cases i
    · exact hv
    · exact continuous_const

/-- Continuous variation on the chart, for any continuous base and time. -/
lemma continuous_timePoint (hb : Continuous b) (hv : Continuous v)
    (hv₀ : ∀ t, v t ≠ 0) (hf : ∀ t, evalTime (b t) (v t) F ≠ 0) :
    Continuous (fun t => timePoint P (b t) (v t) (hv₀ t) (hf t)) := by
  refine (Sol.continuous_iff _).mpr fun a => ?_
  obtain ⟨f, i, j, e⟩ := timePoint_fraction P a
  simp only [e]
  exact ((continuous_evalTime hb hv f).mul
    (((continuous_evalTime hb hv F).inv₀ hf).pow i)).mul ((hv.inv₀ hv₀).pow j)

end SectionConjecture.LogBound.PlaneAnchor.Face
