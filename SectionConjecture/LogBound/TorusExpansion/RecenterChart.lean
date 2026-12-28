import SectionConjecture.LogBound.TorusExpansion.RecenterRadius
import SectionConjecture.LogBound.TorusCharts.FormalLifts

/-!
# Reading the regular logarithmic differential at another centre

On a common disc the recentered expansions form a ring homomorphism.
Étaleness identifies this map with any formal expansion through the same
marked point with the prescribed coordinate derivatives. A presentation
of a logarithmic derivative by a regular fraction therefore transfers
without taking analytic derivatives of that fraction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusExpansion

open OAI.NumberTheory.RankCircuits.EC MvPowerSeries

variable {h : ℕ} {w : World} {r : Fin h → ℝ} {x : Fin h → ℂ}
    {f g : MvPowerSeries (Fin h) ℂ}

private theorem recenter_add (hf : w.Converges r f) (hg : w.Converges r g)
    (hx : x ∈ w.disc r) :
    w.seriesAt (w.sum (f + g)) x = w.seriesAt (w.sum f) x + w.seriesAt (w.sum g) x := by
  obtain ⟨a, ha, he⟩ := w.disc_open hx
  rw [← (hf.analytic.analyticAt hx).seriesAt_add (hg.analytic.analyticAt hx)]
  exact ((hf.add hg).analytic.analyticAt hx).seriesAt_congr ha
    (fun y hy => hf.sum_add hg (he y hy))

private theorem recenter_mul (hf : w.Converges r f) (hg : w.Converges r g)
    (hx : x ∈ w.disc r) :
    w.seriesAt (w.sum (f * g)) x = w.seriesAt (w.sum f) x * w.seriesAt (w.sum g) x := by
  obtain ⟨a, ha, he⟩ := w.disc_open hx
  rw [← (hf.analytic.analyticAt hx).seriesAt_mul (hg.analytic.analyticAt hx)]
  exact ((hf.mul hg).analytic.analyticAt hx).seriesAt_congr ha
    (fun y hy => hf.sum_mul hg (he y hy))

private theorem recenter_C (w : World) (x : Fin h → ℂ) (z : ℂ) :
    w.seriesAt (w.sum (C z)) x = C z := by
  rw [show w.sum (C z : MvPowerSeries (Fin h) ℂ) = fun _ => z from funext (w.sum_C z)]
  exact w.seriesAt_const x z

variable {E : Type} [CommRing E] {u : E →+* MvPowerSeries (Fin h) ℂ}
    (hu : ∀ b, w.Converges r (u b)) (hx : x ∈ w.disc r)

/-- Translate every regular function in a common chart. -/
def recenterHom : E →+* MvPowerSeries (Fin h) ℂ where
  toFun b := w.seriesAt (w.sum (u b)) x
  map_zero' := by rw [map_zero]; simpa only [map_zero] using recenter_C w x 0
  map_one' := by rw [map_one]; simpa only [map_one] using recenter_C w x 1
  map_add' b c := by rw [map_add]; exact recenter_add (hu b) (hu c) hx
  map_mul' b c := by rw [map_mul]; exact recenter_mul (hu b) (hu c) hx

set_option maxHeartbeats 400000 in
/-- Compare only the residue map and the formal coordinate identities. -/
theorem recenterHom_eq {k : Type} [CommRing k] (a : k →+* E)
    (z : Fin h → E) (het : (MvPolynomial.eval₂Hom a z).Etale)
    (ψ : k →+* ℂ) (c : Fin h → ℂ)
    (base : ∀ b, u (a b) = C (ψ b))
    (coords : ∀ i, u (z i) = C (c i) + X i)
    (ρ : E →+* MvPowerSeries (Fin h) ℂ)
    (hbase : ∀ b, ρ (a b) = C (ψ b))
    (hcoords : ∀ i, ρ (z i) = C (c i + x i) + X i)
    (centre : ∀ b, constantCoeff (ρ b) = w.sum (u b) x) :
    recenterHom hu hx = ρ := by
  let L := MvPolynomial (Fin h) k
  let α := MvPolynomial.eval₂Hom a z
  let : Algebra L E := α.toAlgebra
  have : Algebra.Etale L E := RingHom.etale_algebraMap.mp het
  have e : (recenterHom hu hx).comp α = ρ.comp α := by
    apply MvPolynomial.ringHom_ext'
    · apply RingHom.ext
      intro b
      change w.seriesAt (w.sum (u (α (MvPolynomial.C b)))) x = ρ (α (MvPolynomial.C b))
      rw [show α (MvPolynomial.C b) = _ from MvPolynomial.eval₂Hom_C a z b,
        base, recenter_C, hbase]
    · intro i
      change w.seriesAt (w.sum (u (α (MvPolynomial.X i)))) x = ρ (α (MvPolynomial.X i))
      rw [show α (MvPolynomial.X i) = _ from MvPolynomial.eval₂Hom_X' a z i,
        coords, recenter_add (w.converges_C r _) (w.converges_X r _) hx, recenter_C,
        show w.sum (X i : MvPowerSeries (Fin h) ℂ) = fun y => y i from funext (w.sum_X i),
        w.seriesAt_apply, hcoords, map_add, add_assoc]
  have e₀ : constantCoeff.comp (recenterHom hu hx) = constantCoeff.comp ρ :=
    RingHom.ext fun b => ((hu b).analytic.analyticAt hx).constantCoeff_seriesAt.trans (centre b).symm
  exact (TorusCharts.Expansion.existsUnique (S := L) (ρ.comp α) (constantCoeff.comp ρ) rfl).unique
    ⟨e, e₀⟩ ⟨rfl, rfl⟩

/-- A regular presentation at the original centre can be checked
against the prescribed chart entry after clearing its denominator. -/
theorem recenter_partial_of_fraction (i : Fin h) (hf : w.Converges r f)
    (den num : E) (eq : u den * pderiv i f = u num)
    (ρ : E →+* MvPowerSeries (Fin h) ℂ) (hρ : recenterHom hu hx = ρ)
    (nz : ρ den ≠ 0) (B : MvPowerSeries (Fin h) ℂ) (hb : ρ den * B = ρ num) :
    pderiv i (w.seriesAt (w.sum f) x) = B := by
  apply mul_left_cancel₀ nz
  rw [hb, ← hρ, pderiv_seriesAt_sum i hf (converges_pderiv hf i) hx]
  change w.seriesAt (w.sum (u den)) x * _ = w.seriesAt (w.sum (u num)) x
  rw [← recenter_mul (hu den) (converges_pderiv hf i) hx, eq]

end SectionConjecture.LogBound.TorusExpansion
