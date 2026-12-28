import SectionConjecture.LogBound.PlaneAnchor.ProjectiveMotion
import SectionConjecture.LogBound.PlaneAnchor.SmallCorrection
import SectionConjecture.LogBound.PlaneAnchor.FermatNode
import SectionConjecture.LogBound.PlaneAnchor.SignedLift
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Moving projective points off the node of the Fermat pencil

The total space includes the singular fibre. The return path
uses points outside a neighbourhood of its unique singular point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Fermat

open Filter Topology AlgebraicGeometry AlgebraicGeometry.PSpace
open OAI.NumberTheory.Transcendence Analytic Betti Smoothing

/-- Homogeneous coordinates have order y, z, x. -/
def pencil (d : ℕ) (a t : ℂ) (v : Fin 3 → ℂ) : ℂ :=
  v 2 ^ d + v 0 ^ d - (d : ℂ) * a ^ (d - 1) * (v 2 + v 0) * v 1 ^ (d - 1)
    + (2 * ((d : ℂ) - 1) * a ^ d - t) * v 1 ^ d

variable {d : ℕ} {a t : ℂ} {v : Fin 3 → ℂ}

theorem pencil_continuous (d : ℕ) (a : ℂ) : Continuous (Function.uncurry (pencil d a)) := by
  unfold Function.uncurry pencil
  fun_prop

theorem pencil_hom (hd : 3 ≤ d) (a : ℂ) (t : ℂ) (v : Fin 3 → ℂ)
    (hv : pencil d a t v = 0) (c : ℂ) : pencil d a t (c • v) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [← mul_zero (c ^ (n + 1)), ← hv]
  simp only [pencil, Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel, mul_pow, pow_succ]
  ring

theorem pencil_affine (h : v 1 = 1) (d : ℕ) (a t : ℂ) :
    pencil d a t v = deform d a (v 2) + deform d a (v 0) - t := by
  simp only [pencil, h, one_pow, deform]
  ring

/-- Partial in an outer coordinate. -/
def partialValue (d : ℕ) (a : ℂ) (v : Fin 3 → ℂ) (i : Fin 3) : ℂ :=
  d * (v i) ^ (d - 1) - d * a ^ (d - 1) * (v 1) ^ (d - 1)

theorem pencil_regular (hd : 3 ≤ d) (ha : a ^ d = -1)
    (h : pencil d a 0 v = 0) (hne : v ≠ 0)
    (hbad : v 1 = 1 → v 2 = a → v 0 = a → False) (hnorm : v 1 = 1 ∨ v 1 = 0) :
    ∃ i : Fin 3, (i = 0 ∨ i = 2) ∧ partialValue d a v i ≠ 0 := by
  by_contra! hb
  have hy := hb 0 (.inl rfl)
  have hx := hb 2 (.inr rfl)
  rcases hnorm with h1 | h1
  · have he : (summand d a).eval (v 2) + (summand d a).eval (v 0) = 0 := by
      rw [pencil_affine h1, sub_zero] at h
      simpa only [eval_summand, deform] using h
    simp only [partialValue, h1, one_pow, mul_one] at hx hy
    have he' := (node hd (a := a) (by simp [ha]) (by simp [ha])
      (t := 0) (by simp) (v 2) (v 0)).mp
      ⟨he, by simpa only [eval_derivative_summand] using hx,
        by simpa only [eval_derivative_summand] using hy⟩
    exact hbad h1 he'.2.1 he'.2.2.1
  · have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk : d - 1 ≠ 0 := by omega
    simp only [partialValue, h1, zero_pow hk, mul_zero, sub_zero,
      mul_eq_zero, hd', false_or] at hx hy
    apply hne
    ext1 i
    fin_cases i
    · exact eq_zero_of_pow_eq_zero hy
    · exact h1
    · exact eq_zero_of_pow_eq_zero hx

/-- Vary one homogeneous coordinate without changing the others. -/
def perturb (i : Fin 3) (v : Fin 3 → ℂ) (z : ℂ) (j : Fin 3) : ℂ :=
  v j + if j = i then z else 0

lemma perturb_zero (i : Fin 3) (v : Fin 3 → ℂ) : perturb i v 0 = v := by
  ext1 j
  simp [perturb]

private lemma deriv_outer (d : ℕ) (a t : ℂ) (v : Fin 3 → ℂ)
    {i : Fin 3} (hi : i = 0 ∨ i = 2) :
    deriv (fun z => pencil d a t (perturb i v z)) 0 = partialValue d a v i := by
  let C := (d : ℂ) * a ^ (d - 1)
  let D := 2 * ((d : ℂ) - 1) * a ^ d - t
  have hv (j : Fin 3) : HasDerivAt (fun z : ℂ => v j + z) 1 0 :=
    (hasDerivAt_id' (0 : ℂ)).const_add _
  rcases hi with rfl | rfl
  · have h := (((((hv 0).fun_pow d).const_add (v 2 ^ d)).sub
      ((((hv 0).const_add (v 2)).const_mul C).mul_const (v 1 ^ (d - 1)))).add_const
      (D * v 1 ^ d)).deriv
    simpa [partialValue, pencil, perturb, C, D] using h
  · have h := (((((hv 2).fun_pow d).add_const (v 0 ^ d)).sub
      ((((hv 2).add_const (v 0)).const_mul C).mul_const (v 1 ^ (d - 1)))).add_const
      (D * v 1 ^ d)).deriv
    simpa [partialValue, pencil, perturb, C, D] using h

private lemma regular_correction (d : ℕ) (a : ℂ) (v : Fin 3 → ℂ)
    (h : pencil d a 0 v = 0) {i : Fin 3} (hi : i = 0 ∨ i = 2)
    (hpart : partialValue d a v i ≠ 0) :
    ∃ c : ℂ × (Fin 3 → ℂ) → (Fin 3 → ℂ), ∀ᶠ z in 𝓝 ((0 : ℂ), v),
      ContinuousAt c z ∧ pencil d a z.1 (c z) = 0 ∧
      (pencil d a z.1 z.2 = 0 → c z = z.2) := by
  let G : (ℂ × (Fin 3 → ℂ)) × ℂ → ℂ := fun z =>
    pencil d a z.1.1 (perturb i z.1.2 z.2)
  have hz : G ((0, v), 0) = 0 := by simpa [G, perturb_zero] using h
  have hG : ContDiffAt ℂ 1 G ((0, v), 0) := by
    rcases hi with rfl | rfl <;> simp [G, pencil, perturb] <;> fun_prop
  have hp : deriv (fun z => G ((0, v), z)) 0 ≠ 0 := by
    exact (deriv_outer d a 0 v hi).trans_ne hpart
  obtain ⟨f, hf⟩ := small_correction G (0, v) hz hG hp
  refine ⟨fun z => perturb i z.2 (f z), ?_⟩
  filter_upwards [hf] with z hz'
  refine ⟨?_, hz'.2.1, fun he => ?_⟩
  · apply continuousAt_pi.mpr
    intro j
    simp only [perturb]
    split_ifs
    · exact ((continuous_apply j).continuousAt.comp continuousAt_snd).add hz'.1
    · exact ((continuous_apply j).continuousAt.comp continuousAt_snd).add continuousAt_const
  · have he' : G (z, 0) = 0 := by simpa [G, perturb_zero] using he
    rw [hz'.2.2 he', perturb_zero]

/-- The projective family, including the singular member. -/
abbrev Pencil (d : ℕ) (a : ℂ) := ↥(locus (pencil d a))

/-- The parameter on the projective family. -/
def time {d : ℕ} {a : ℂ} (x : Pencil d a) : ℂ := x.val.1

/-- The point where the two branches meet. -/
def vertex (a : ℂ) : CP (Fin 3) := CP.proj ![a, 1, a]

/-- No other point of the central fibre is needed as an exception,
including on the line at infinity. -/
theorem pencil_move (hd : 3 ≤ d) (ha : a ^ d = -1)
    (x : Pencil d a) (h : x.val.1 = 0) (hne : x.val.2 ≠ vertex a) :
    CanMove (fun y : Pencil d a => y.val.1) ∅ x := by
  obtain ⟨i, hi, hk⟩ : ∃ i, InChart x.val.2 i ∧
      (normVec i x.val.2 1 = 1 ∨ normVec i x.val.2 1 = 0) := by
    by_cases h1 : InChart x.val.2 1
    · exact ⟨1, h1, Or.inl h1.normVec_self⟩
    obtain ⟨j, hj⟩ := exists_inChart x.val.2
    refine ⟨j, hj, Or.inr ?_⟩
    by_contra hne'
    exact h1 (hj.rep.inChart_iff.mpr (isUnit_iff_ne_zero.mpr hne'))
  let v := normVec i x.val.2
  have hh : pencil d a 0 v = 0 := h ▸ x.property v hi.rep
  have hbad : v 1 = 1 → v 2 = a → v 0 = a → False := by
    intro h1 h2 h0
    have eq : v = ![a, 1, a] := by
      ext1 j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    exact hne ((CP.proj_of_rep hi.rep).symm.trans (congrArg CP.proj eq))
  obtain ⟨j, hj, hpart⟩ := pencil_regular hd ha hh (CP.rep_ne_zero hi.rep) hbad hk
  obtain ⟨c, hc⟩ := regular_correction d a v hh hj hpart
  apply canMove_of_correction _ (pencil_hom hd a) x i hi c
  rw [h]
  exact hc

end SectionConjecture.LogBound.PlaneAnchor.Fermat
