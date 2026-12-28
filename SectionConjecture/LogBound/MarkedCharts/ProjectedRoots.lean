import SectionConjecture.LogBound.MarkedCharts.KummerFactors

/-!
# Projecting the nominated generator and all selected roots

For #2720, trmark 7–31. The generator uses the factor for a root of
minus one, while the selected coordinates use the factors for the given
units. Lower both kinds of labels by the same power.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts

open AlgebraicGeometry Matrix Polynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink EtalePathAction PeriodLemmas.Kummer
open LevelTorsors TorusCharts.LevelMarkings

variable {R : Type} [CommRing R]

namespace DyadicCover

/-- The universal unit itself satisfies the power equation before
choosing a complex solution. -/
theorem root_power (u : Rˣ) (b : ℕ) :
    (root u b : RingAt u b) ^ (2 ^ b : ℕ) = algebraMap R (RingAt u b) (u : R) := by
  change (AdjoinRoot.root (X ^ (2 ^ b : ℕ) - C (u : R))) ^ (2 ^ b : ℕ) = _
  have h := AdjoinRoot.eval₂_root (X ^ (2 ^ b : ℕ) - C (u : R))
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  exact h

/-- The generator factor has exponent one level below the common
order, with value minus one there. -/
theorem generator_power (b : ℕ) :
    (root (-1 : Rˣ) b : RingAt (-1 : Rˣ) b) ^ (2 ^ (b + 1) : ℕ) = 1 := by
  rw [pow_succ, pow_mul, root_power]
  simp

end DyadicCover

namespace LevelFactors

variable {H : Hall} {I N J : Type} {ι : N → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {b l : ℕ} (F : ∀ n, Torsor R (GL (ι n) (ZMod (2 ^ (b + 1)))))
    (u : I → Rˣ) [ConnectedSpace (PrimeSpectrum R)]
    (σ : H.A →+* R) {x y : R →+* ℂ} {s t : H.Mark}
    (hx : x.comp σ = H.eval s) (hy : y.comp σ = H.eval t) (γ : Line x y)

set_option maxHeartbeats 400000 in
/-- Both transport tests for the scalar part of the marked jet, along
the projection of the path used on the named factors. -/
theorem projected_roots (h₂ : IsUnit (2 : R)) (hl : l ≤ b + 1)
    (sel : J → I) (v : J → H.Aˣ) (hv : ∀ j, (u (sel j) : R) = σ (v j))
    (f : Frames (family F u) x) (g : Frames (family F u) y)
    (hg : letI := etale F u h₂
          ∀ i, sol γ (f i) = g i) :
    let a := (roots F u x).atLevel hl f
    let c := (roots F u y).atLevel hl g
    (cover 2 (1 : H.Aˣ) l).Moves (Tangent.send σ hx hy γ) (a.ζ : ℂ) (c.ζ : ℂ) ∧
    ∀ j, (cover 2 (v j) l).Moves (Tangent.send σ hx hy γ)
      (a.r (sel j) : ℂ) (c.r (sel j) : ℂ) := by
  letI := etale F u h₂
  intro a c
  constructor
  · let i : N ⊕ Option I := .inr none
    let z : family F u i := (DyadicCover.root (-1 : Rˣ) b).val
    have hz : z ^ (2 ^ (b + 1) : ℕ) = algebraMap R (family F u i) (σ ((1 : H.Aˣ) : H.A)) := by
      rw [Units.val_one, map_one, map_one]
      exact DyadicCover.generator_power b
    have m := moves_of_long_factor σ hx hy γ hl 1 (f i) z hz
    rw [hg i] at m
    exact m
  · intro j
    let i : N ⊕ Option I := .inr (some (sel j))
    let z : family F u i := (DyadicCover.root (u (sel j)) (b + 1)).val
    have hz : z ^ (2 ^ (b + 1) : ℕ) = algebraMap R (family F u i) (σ (v j)) := by
      rw [← hv]
      exact DyadicCover.root_power (u (sel j)) (b + 1)
    have m := moves_of_long_factor σ hx hy γ hl (v j) (f i) z hz
    rw [hg i] at m
    exact m

end LevelFactors
end SectionConjecture.LogBound.MarkedCharts
