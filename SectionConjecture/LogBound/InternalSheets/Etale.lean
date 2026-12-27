import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Analytic continuation of points in an étale algebra

Lemma 22.4(a), addendum Prop. 42(a), trmark 119–145 and trmean 258–270.
In complex coordinates on the base, continue each marked point separately.
On a standard étale neighbourhood the distinguished coordinate is a simple
root. The polynomial and inverted denominator give a single neighbourhood
on which **all** the regular functions upstairs are holomorphic.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open Polynomial Filter Topology

variable {R D : Type*} [CommRing R] [CommRing D] [Algebra R D]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] {V : Set U} {x : U}

/-- Polynomial evaluation with holomorphically varying coefficients and argument. -/
theorem contDiffOn_eval₂ {ρ : U → (R →+* ℂ)} {u : U → ℂ}
    (hρ : ∀ r, ContDiffOn ℂ 1 (fun z => ρ z r) V) (hu : ContDiffOn ℂ 1 u V) (p : R[X]) :
    ContDiffOn ℂ 1 (fun z => p.eval₂ (ρ z) (u z)) V := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval₂_add]
    exact hp.add hq
  | monomial i a =>
    simp only [eval₂_monomial]
    exact (hρ a).mul (hu.pow i)

variable [CompleteSpace U]

/-- Continue a simple root without labelling the other roots. -/
theorem continue_root (hV : IsOpen V) (hx : x ∈ V)
    (ρ : U → (R →+* ℂ)) (hρ : ∀ r, ContDiffOn ℂ 1 (fun z => ρ z r) V)
    (p : R[X]) (y : ℂ) (hy : p.eval₂ (ρ x) y = 0)
    (hd : p.derivative.eval₂ (ρ x) y ≠ 0) :
    ∃ u : U → ℂ, u x = y ∧ ContDiffAt ℂ 1 u x ∧
      ∀ᶠ z in 𝓝 x, p.eval₂ (ρ z) (u z) = 0 := by
  let F (v : U × ℂ) := p.eval₂ (ρ v.1) v.2
  have hF : ContDiffAt ℂ 1 F (x, y) := by
    have h : ContDiffOn ℂ 1 F (Prod.fst ⁻¹' V) :=
      contDiffOn_eval₂ (ρ := ρ ∘ Prod.fst)
        (fun r => (hρ r).comp contDiffOn_fst (fun _ h => h)) contDiffOn_snd p
    exact h.contDiffAt (continuousAt_fst.preimage_mem_nhds (hV.mem_nhds hx))
  have hin : HasFDerivAt (fun w : ℂ => (x, w)) (ContinuousLinearMap.inr ℂ U ℂ) y :=
    (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
  have hpart := ((hF.differentiableAt one_ne_zero).hasFDerivAt.comp y hin)
  have he : F ∘ (fun w : ℂ => (x, w)) = fun w => (p.map (ρ x)).eval w :=
    funext fun _ => eval₂_eq_eval_map _
  rw [he] at hpart
  have hder := hpart.unique ((p.map (ρ x)).hasFDerivAt y)
  rw [derivative_map, ← eval₂_eq_eval_map] at hder
  have hi : (fderiv ℂ F (x, y) ∘L ContinuousLinearMap.inr ℂ U ℂ).IsInvertible := by
    rw [hder]
    refine ⟨(LinearEquiv.smulOfNeZero ℂ ℂ _ hd).toContinuousLinearEquiv, ?_⟩
    ext
    exact mul_comm _ _
  refine ⟨_, hF.implicitFunction_apply_self one_ne_zero hi,
    hF.contDiffAt_implicitFunction one_ne_zero hi, ?_⟩
  exact (hF.eventually_apply_implicitFunction one_ne_zero hi).mono fun _ h => h.trans hy

private theorem map_aeval {q : D →+* ℂ} {b : R →+* ℂ} (hq : q.comp (algebraMap R D) = b)
    (d : D) (p : R[X]) : q (aeval d p) = p.eval₂ b (q d) := by
  rw [aeval_def, hom_eval₂, hq]

private theorem point_of_root (P : StandardEtalePresentation R D) (b : R →+* ℂ) (y : ℂ)
    (hf : P.f.eval₂ b y = 0) (hg : P.g.eval₂ b y ≠ 0) :
    ∃! q : D →+* ℂ, q.comp (algebraMap R D) = b ∧ q P.x = y := by
  let := b.toAlgebra
  have hy : P.P.HasMap y := ⟨hf, isUnit_iff_ne_zero.mpr hg⟩
  let s := (P.P.lift y hy).comp P.equivRing.toAlgHom
  have hs : s P.x = y := by simp [s]
  refine ⟨s.toRingHom, ⟨s.comp_algebraMap, hs⟩, ?_⟩
  rintro q ⟨hq, hqx⟩
  let a : D →ₐ[R] ℂ := ⟨q, fun r => DFunLike.congr_fun hq r⟩
  have ha : a = s := P.hom_ext (hqx.trans hs.symm)
  exact congrArg AlgHom.toRingHom ha

private theorem lift_standard (P : StandardEtalePresentation R D) (hV : IsOpen V) (hx : x ∈ V)
    (ρ : U → (R →+* ℂ)) (hρ : ∀ r, ContDiffOn ℂ 1 (fun z => ρ z r) V)
    (q : D →+* ℂ) (hq : q.comp (algebraMap R D) = ρ x) :
    ∃ T ∈ 𝓝 x, T ⊆ V ∧ ∃ s : U → (D →+* ℂ), s x = q ∧
      (∀ z ∈ T, (s z).comp (algebraMap R D) = ρ z) ∧
      ∀ d, ContDiffOn ℂ 1 (fun z => s z d) T := by
  have hf : P.f.eval₂ (ρ x) (q P.x) = 0 := by
    rw [← map_aeval hq, P.hasMap.1, map_zero]
  have hd : P.f.derivative.eval₂ (ρ x) (q P.x) ≠ 0 := by
    rw [← map_aeval hq]
    exact ((StandardEtalePair.HasMap.isUnit_derivative_f P.P P.hasMap).map q).ne_zero
  obtain ⟨u, hu, hdu, huF⟩ := continue_root hV hx ρ hρ P.f _ hf hd
  obtain ⟨L, hL, hduL⟩ := hdu.contDiffOn le_rfl (by simp)
  have hpoly (p : R[X]) :
      ContDiffOn ℂ 1 (fun z => p.eval₂ (ρ z) (u z)) (V ∩ L) :=
    contDiffOn_eval₂ (fun r => (hρ r).mono Set.inter_subset_left)
      (hduL.mono Set.inter_subset_right) p
  have hVL := inter_mem (hV.mem_nhds hx) hL
  have hg : P.g.eval₂ (ρ x) (u x) ≠ 0 := by
    rw [hu, ← map_aeval hq]
    exact (P.hasMap.2.map q).ne_zero
  have hg' := ((hpoly P.g).contDiffAt hVL).continuousAt.eventually_ne hg
  let T := (V ∩ L) ∩ {z | P.f.eval₂ (ρ z) (u z) = 0 ∧ P.g.eval₂ (ρ z) (u z) ≠ 0}
  have hT : T ∈ 𝓝 x := inter_mem hVL (huF.and hg')
  have hpoint (z : U) (hz : z ∈ T) := point_of_root P (ρ z) (u z) hz.2.1 hz.2.2
  classical
  let s (z : U) := if hz : z ∈ T then (hpoint z hz).choose else q
  have hs (z : U) (hz : z ∈ T) : (s z).comp (algebraMap R D) = ρ z ∧ s z P.x = u z := by
    simp only [s, dite_eq_left hz]
    exact (hpoint z hz).choose_spec.1
  refine ⟨T, hT, fun _ h => h.1.1, s, ?_, fun z hz => (hs z hz).1, fun d => ?_⟩
  · have h := mem_of_mem_nhds hT
    exact (hpoint x h).unique (hs x h) ⟨hq, hu.symm⟩
  · obtain ⟨p, n, he⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x d
    refine ((hpoly p).mono (Set.inter_subset_left (s := V ∩ L)) |>.div
      (((hpoly P.g).mono Set.inter_subset_left).pow n) (fun _ h => pow_ne_zero n h.2.2)).congr ?_
    intro z hz
    have he' := congrArg (s z) he
    rw [map_mul, map_pow, map_aeval (hs z hz).1, map_aeval (hs z hz).1, (hs z hz).2] at he'
    exact (eq_div_iff (pow_ne_zero n hz.2.2)).mpr he'

/-- The analytic branch through any given point of an étale algebra. Restricting the
standard étale chart back to the algebra gives a common domain for every coordinate.
Lemma 22.4(a), addendum Prop. 42(a). -/
theorem lift_etale [Algebra.Etale R D] (hV : IsOpen V) (hx : x ∈ V)
    (ρ : U → (R →+* ℂ)) (hρ : ∀ r, ContDiffOn ℂ 1 (fun z => ρ z r) V)
    (q : D →+* ℂ) (hq : q.comp (algebraMap R D) = ρ x) :
    ∃ T ∈ 𝓝 x, T ⊆ V ∧ ∃ s : U → (D →+* ℂ), s x = q ∧
      (∀ z ∈ T, (s z).comp (algebraMap R D) = ρ z) ∧
      ∀ d, ContDiffOn ℂ 1 (fun z => s z d) T := by
  have : (RingHom.ker q).IsPrime := RingHom.ker_isPrime q
  obtain ⟨f, hf, h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) (RingHom.ker q)
  let L := Localization.Away f
  let j := algebraMap D L
  let q' : L →+* ℂ := IsLocalization.Away.lift f (g := q) (isUnit_iff_ne_zero.mpr hf)
  have he : q'.comp j = q :=
    RingHom.ext fun a => IsLocalization.Away.lift_eq f (g := q) (isUnit_iff_ne_zero.mpr hf) a
  have hq' : q'.comp (algebraMap R L) = ρ x := by
    rw [IsScalarTower.algebraMap_eq R D L, ← RingHom.comp_assoc, he, hq]
  obtain ⟨P⟩ := h.nonempty_standardEtalePresentation
  obtain ⟨T, hT, hTV, s, hs, hsρ, hsd⟩ := lift_standard P hV hx ρ hρ q' hq'
  refine ⟨T, hT, hTV, fun z => (s z).comp j, by simp only [hs, he],
    fun z hz => ?_, fun d => hsd (j d)⟩
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq R D L, hsρ z hz]

end

end SectionConjecture.LogBound.InternalSheets
