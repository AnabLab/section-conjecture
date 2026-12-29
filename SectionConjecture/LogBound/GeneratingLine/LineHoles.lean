import Mathlib.FieldTheory.Perfect
import OAI.NumberTheory.Transcendence.Shared.LinearNormalization
import SectionConjecture.LogBound.GeneratingLine.Shadows
import SectionConjecture.LogBound.GeneratingLine.SimplePullback
import SectionConjecture.LogBound.GeneratingLine.ZeroTwo
import SectionConjecture.LogBound.GeneratingLine.LineDegree
import SectionConjecture.LogBound.GeneratingLine.NoFixedZero
import SectionConjecture.LogBound.GeneratingLine.Specialization
import SectionConjecture.LogBound.GeneratingLine.FixedPoles
import SectionConjecture.LogBound.GeneratingLine.RetainPaths

/-! A nonempty polynomial condition for the reduced punctures at the
reference input, and its simultaneous use with the generating paths. -/

set_option autoImplicit false

noncomputable section
open scoped unitInterval
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c v : ι → E}

local notation "ιC" => (MvPolynomial.C : ℂ →+* MvPolynomial ι ℂ)

private theorem no_remaining_fixed (P : Formula c v) (m : ℕ)
    (g : MvPolynomial ι ℂ) (hg : g ≠ 0) (x : ι → ℂ)
    (hQ : ∀ a : ι → E, ∃ Q : ℂ[X], (P.perturb m a).cleared g x = X ^ 2 * Q ∧
      Q.eval 0 ≠ 0 ∧ Q.eval 1 ≠ 0) (w : ℂ) :
    (P.remaining m g x).eval (ιC w) ≠ 0 := by
  have he (a : ι → E) {Q : ℂ[X]} (h : (P.perturb m a).cleared g x = X ^ 2 * Q) :
      MvPolynomial.eval (algebraMap E ℂ ∘ a) ((P.remaining m g x).eval (ιC w)) = Q.eval w := by
    rw [← eval₂_at_apply, ← eval_map, MvPolynomial.eval_C, P.remaining_spec m g x a h]
  suffices ∃ a : ι → E, ∃ Q : ℂ[X], (P.perturb m a).cleared g x = X ^ 2 * Q ∧
      Q.eval w ≠ 0 by
    obtain ⟨a, Q, h, hn⟩ := this
    intro hzero
    exact hn (by rw [← he a h, hzero, _root_.map_zero])
  by_cases h : w = 0 ∨ w = 1
  · obtain ⟨Q, hm, hl, hr⟩ := hQ 0
    exact ⟨0, Q, hm, h.elim (fun e => e.symm ▸ hl) (fun e => e.symm ▸ hr)⟩
  obtain ⟨a, ha⟩ := P.no_fixed_zero x g hg m w (not_or.mp h).1 (not_or.mp h).2
  obtain ⟨Q, hm, _⟩ := hQ a
  exact ⟨a, Q, hm, fun hw => ha (by rw [hm, eval_mul, hw, mul_zero])⟩

omit [Fintype ι] in
private theorem positive_complement {g : MvPolynomial ι ℂ}
    (hg : g ≠ 0) (x : ι → ℂ) (hx : MvPolynomial.eval x g = 0) : 0 < g.totalDegree := by
  by_contra! h
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
  rw [he, MvPolynomial.eval_C] at hx
  exact hg (he.trans (by rw [hx, _root_.map_zero]))

/-- A coefficient nonvanishing criterion, over the complex reference point.
The two indicated coordinates are the two vertical coordinates of U × U.
Apply at the generic point of the zero section of the axis family. -/
theorem good_perturbations (P : Formula c v)
    (x : ι → ℂ) (l r : ι) (hlr : l ≠ r)
    (xl : x l = 0) (xr : x r = 0) (vl : v l = 1) (vr : v r = 1)
    (g : MvPolynomial ι ℂ) (sq : Squarefree g)
    (face : ∃ h : MvPolynomial ι ℂ,
      g = MvPolynomial.X l * MvPolynomial.X r * h ∧ MvPolynomial.eval x h ≠ 0)
    (aux : MvPolynomial.eval (algebraMap E ℂ ∘ c) g ≠ 0) :
    ∃ (m : ℕ) (T : MvPolynomial ι ℂ), T ≠ 0 ∧
      ∀ a : ι → E, MvPolynomial.eval (algebraMap E ℂ ∘ a) T ≠ 0 →
        GoodHoles (P.perturb m a) g x := by
  have hdeg : 0 < g.totalDegree := by
    apply positive_complement sq.ne_zero x
    obtain ⟨h, he, _⟩ := face
    simp [he, xl]
  obtain ⟨m, hm⟩ := (P.perturb_degree g).exists
  let Q := P.remaining m g x
  let D := P.D.map (algebraMap E ℂ)
  have hq := fun a => (P.perturb m a).zero_two x l r hlr xl xr vl vr g face aux
  have fixed : ∀ w : ℂ, Q.eval (ιC w) ≠ 0 :=
    no_remaining_fixed P m g sq.ne_zero x hq
  have hmul := P.remaining_mul m g x fun a => by
    obtain ⟨q, he, _⟩ := hq a
    exact ⟨q, he⟩
  have hs : Squarefree Q := P.remaining_squarefree m g sq x hmul fixed
  have hcop := coprime_of_no_fixed_zero Q D P.pole_ne fixed
  obtain ⟨T, ht, hT⟩ := specialization Q (D.map ιC)
    (PerfectField.separable_iff_squarefree.mpr (squarefree_fraction Q hs)) hcop
  refine ⟨m, T * MvPolynomial.homogeneousComponent g.totalDegree g,
    mul_ne_zero ht (OAI.NumberTheory.Transcendence.Shared.LinearNormalization.topComponent_ne_zero
      sq.ne_zero), fun a ha => ?_⟩
  rw [_root_.map_mul, mul_ne_zero_iff] at ha
  obtain ⟨q, hq', hzero, hone⟩ := hq a
  obtain ⟨hsep, hcp⟩ := hT _ ha.1
  have e : Q.map (MvPolynomial.eval (algebraMap E ℂ ∘ a)) = q :=
    P.remaining_spec _ _ _ _ hq'
  rw [e] at hsep hcp
  rw [Formula.map_eval_C] at hcp
  have hq0 : q ≠ 0 := fun h => hzero (by rw [h, eval_zero])
  have hnum := hm a ha.2 x
  rw [hq', natDegree_mul (pow_ne_zero 2 X_ne_zero) hq0, natDegree_X_pow] at hnum
  have hl : 3 ≤ (m + 3) * g.totalDegree :=
    le_trans (by omega : 3 ≤ m + 3) (Nat.le_mul_of_pos_right _ hdeg)
  refine ⟨q, hq', hsep, hzero, hone, hcp, by omega, fun b => ?_⟩
  rw [hm a ha.2 b, ← hnum, add_comm]

/-- One ground-field formula realizes all prescribed tracks on the
horizontal compact set. At the reference input it has simple remaining
holes, disjoint from the fixed poles and the two marked values. -/
theorem exists_good_formula (dense : DenseRange (algebraMap E ℂ))
    (c v : ι → E) (K : Set (ι → ℂ)) (hK : IsCompact K)
    (x : ι → ℂ) (l r : ι) (hlr : l ≠ r)
    (xl : x l = 0) (xr : x r = 0) (vl : v l = 1) (vr : v r = 1)
    (g : MvPolynomial ι ℂ) (sq : Squarefree g)
    (face : ∃ h : MvPolynomial ι ℂ,
      g = MvPolynomial.X l * MvPolynomial.X r * h ∧ MvPolynomial.eval x h ≠ 0)
    (aux : MvPolynomial.eval (algebraMap E ℂ ∘ c) g ≠ 0)
    {J : Type} [Finite J] (γ : J → Path (algebraMap E ℂ ∘ c) (algebraMap E ℂ ∘ c))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Formula c v, Shadows P K γ δ ∧ GoodHoles P g x := by
  obtain ⟨P, hp⟩ := exists_formula dense c v K hK γ δ hδ
  obtain ⟨m, T, ht, hT⟩ := good_perturbations P x l r hlr xl xr vl vr g sq face aux
  obtain ⟨a, ha, he⟩ := retain_paths dense hK P hp m T ht
  exact ⟨P.perturb m a, he, hT a ha⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
