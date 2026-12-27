import SectionConjecture.LogBound.GeneratingLine.GroundFamily
import SectionConjecture.LogBound.GeneratingLine.GroundEquation
import SectionConjecture.LogBound.GeneratingLine.PoleRadical

/-! A single divisor over the horizontal base. Its roots include zero,
the fixed poles without multiplicity, and all other excluded points. -/

set_option autoImplicit false

noncomputable section
open Polynomial

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

variable {E : Type} [Field E] [Algebra E ℂ] {ι : Type} [Fintype ι]

variable {c v : ι → E}

namespace Formula

local notation "σ" => (algebraMap E ℂ)
local notation "A" => MvPolynomial ι E
local notation "base" => (MvPolynomial.C : E →+* A)

def holes (P : Formula c v) (l r : ι) (g : MvPolynomial ι E) (d : E[X]) :
    A[X] :=
  X * d.map base * P.residual l r g

omit [Algebra E ℂ] in
theorem holes_zero (P : Formula c v) (l r : ι) (g : MvPolynomial ι E) (d : E[X]) :
    (P.holes l r g d).eval 0 = 0 := by simp [holes]

/-- The leading coefficient, discriminant and auxiliary value can be
inverted together without losing the designated input. -/
theorem holes_reference (P : Formula c v) (l r : ι) (g : MvPolynomial ι E)
    (face : ∃ h, g = MvPolynomial.X l * MvPolynomial.X r * h)
    (x : ι → ℂ) (xl : x l = 0) (xr : x r = 0)
    (hg : GoodHoles P (MvPolynomial.map σ g) x) :
    ∃ d : E[X], d ∣ P.D ∧ (∃ n : ℕ, P.D ∣ d ^ n) ∧
      let p := P.holes l r g d
      let t := p.map (MvPolynomial.aeval (R := E) x).toRingHom
      t.natDegree = p.natDegree ∧ 2 ≤ p.natDegree ∧ t.Separable ∧ t.eval 1 ≠ 0 := by
  obtain ⟨d, hm, hs, hd0, hd1, hd, he⟩ := exists_pole_radical P.D P.at_zero P.at_one
  obtain ⟨Q, hQ, hsep, h0, h1, hc, hn, hf⟩ := hg
  have hm0 : (d.map σ).eval 0 ≠ 0 := by
    simpa using (eval_map_apply (p := d) (algebraMap E ℂ) (0 : E)).trans_ne
      ((map_ne_zero_iff _ (σ).injective).mpr hd0)
  have hm1 : (d.map σ).eval 1 ≠ 0 := by
    simpa using (eval_map_apply (p := d) (algebraMap E ℂ) (1 : E)).trans_ne
      ((map_ne_zero_iff _ (σ).injective).mpr hd1)
  obtain ⟨hs', ha, hdeg⟩ := independent_divisor hs.map hm0 hm1
    (_root_.map_dvd (Polynomial.mapRingHom σ) hd) hsep h0 h1 hc hn
  obtain ⟨hq, hqdeg⟩ := P.residual_at l r g face x xl xr hQ hf hsep.ne_zero
  refine ⟨d, hd, he, ?_⟩
  dsimp only
  have hq0 : P.residual l r g ≠ 0 := ne_zero_of_natDegree_gt (hqdeg.symm ▸ hn)
  have hdne : d.map base ≠ 0 := (hm.map _).ne_zero
  simp only [holes, Polynomial.map_mul, Polynomial.map_X, map_aeval_C, hq]
  rw [hdeg, natDegree_mul (mul_ne_zero X_ne_zero hdne) hq0, natDegree_mul X_ne_zero hdne,
    natDegree_X, hm.natDegree_map, hm.natDegree_map, hqdeg]
  exact ⟨rfl, by omega, hs', ha⟩

/-- The exact complement in each fibre, even where the base does not
embed in the complex numbers. -/
theorem holes_iff (P : Formula c v) (l r : ι) (g : MvPolynomial ι E)
    (face : ∃ h, g = MvPolynomial.X l * MvPolynomial.X r * h)
    (d : E[X]) (hd : d ∣ P.D) (he : ∃ n : ℕ, P.D ∣ d ^ n)
    (b : ι → ℂ) (w : ℂ) :
    ((P.holes l r g d).map (MvPolynomial.aeval (R := E) b).toRingHom).eval w ≠ 0 ↔
      w ≠ 0 ∧ aeval w P.D ≠ 0 ∧
      MvPolynomial.eval (P.atPoint (onFace l r b) w) (MvPolynomial.map σ g) ≠ 0 := by
  obtain ⟨n, hn⟩ := he
  have hd' : aeval w d ≠ 0 ↔ aeval w P.D ≠ 0 := by
    refine ⟨fun h => ne_zero_of_dvd_ne_zero (pow_ne_zero n h) ?_,
      fun h => ne_zero_of_dvd_ne_zero h (_root_.map_dvd _ hd)⟩
    rw [← _root_.map_pow]
    exact _root_.map_dvd _ hn
  simp only [holes, Polynomial.map_mul, Polynomial.map_X, map_aeval_C, eval_mul, eval_X,
    eval_map_algebraMap, mul_ne_zero_iff, hd', and_assoc]
  refine and_congr_right fun hw => and_congr_right fun hp => ?_
  have h := congrArg (eval w) (P.family_map l r g b)
  rw [P.family_eq l r g face, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    eval_mul, eval_pow, eval_X, P.eval_cleared _ _ hp] at h
  have key := (congrArg (· ≠ 0) h).to_iff
  rw [mul_ne_zero_iff, and_iff_right (pow_ne_zero _ hw),
    mul_ne_zero_iff, and_iff_right (pow_ne_zero _ hp)] at key
  exact key

end Formula

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
