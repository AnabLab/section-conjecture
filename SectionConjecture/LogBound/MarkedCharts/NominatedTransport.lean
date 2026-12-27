import SectionConjecture.LogBound.MarkedCharts.PrincipalPath
/-!
# Projected paths at a nominated algebraic tuple

Trmark 397–425. Use the generator and roots already in the given
algebraic tuple. Identifying the horizontal starting point is a
change of base point by equality, with no new choice of a path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PadicSchanuel Radicals ArcGates
open HahnSeries (C)
open AlgebraicGeometry Matrix PeriodBounds MarkedSystems
open TorusCharts.LevelMarkings EtalePathAction

variable {J K : Type} [Fintype J] [Field K] [CharZero K]
    {e : J → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {h : J → ℝ} (τ : completedAt v →+* ℂ)
    {ν : AbsoluteValue ℂ ℝ} {z w : J → completedAt v}

variable {R N I : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    {ι : N → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {b : ℕ} (F : ∀ n, Torsor R (GL (ι n) (ZMod (2 ^ (b + 1))))) (u : I → Rˣ)

open DyadicCover

omit [CharZero K] [ConnectedSpace (PrimeSpectrum R)] in
private theorem root_val (u : Rˣ) (b : ℕ) {a : R →+* K} (t : Sol a (RingAt u b)) :
    (t (root u b)) ^ (2 ^ b : ℕ) = a u :=
  congrArg Units.val (DyadicCover.power u b t)

/-- Reindex the start of the chosen path by equality. -/
def fromBase {x x' y : R →+* ℂ} (hx : x = x') (q : Line x y) : Line x' y := hx ▸ q

private theorem moveBase (h₂ : IsUnit (2 : R)) {x x' y : R →+* ℂ} (hx : x = x')
    (q : Line x y) (ζ : ℂ) (P : I → ℂ) (d : I → ℂˣ) :
    letI := etale F u h₂
    (∀ t : Frames (family F u) x,
      ζ = ((roots F u x).long t).ζ →
      (∀ i, P i = ((roots F u x).long t).r i) →
      ∃ hd, ∀ j, sol q (t j) = transport F u d q hd t j) →
    ∀ t : Frames (family F u) x',
      ζ = ((roots F u x').long t).ζ →
      (∀ i, P i = ((roots F u x').long t).r i) →
      ∃ hd, ∀ j, sol (fromBase hx q) (t j) = transport F u d (fromBase hx q) hd t j := by
  subst x'
  exact fun h => h
/-- After embedding, the geometric action on every nominated factor
agrees with the componentwise formula for the specified branches.
Apply this to each tuple and long branch from `nominated_pair`. -/
theorem nominated_on_path (h₂ : IsUnit (2 : R))
    (wild₀ : wild v (2 ^ (b + 1)) = 0) (hν : ∀ x, ν (τ x) = ‖x‖)
    (hv : IsNonarchimedean ν) (hz : ∀ j, ‖z j‖ < rad e h j) (hw : ∀ j, ‖w j‖ < rad e h j)
    (ρ : R →+* ↥(absoluteRing σ z ⊓ absoluteRing σ w))
    (g : I → Puiseux J K) (H : ∀ i, Bill e v σ h 0 0 (g i)) (hg : ∀ i, Based (g i))
    (zero : ∀ i, eval σ z (g i) = 0)
    (a : R →+* K) (t : Frames (family F u) a)
    (hP : ∀ i, (ρ (u i)).val = C (a (u i)) * (1 + g i))
    (d : I → ℂˣ) (hd : ∀ i, Branch (2 ^ (b + 1)) ν (τ (eval σ w (g i))) (d i)) :
    let x := atParameter τ (show absoluteRing σ z ⊓ absoluteRing σ w ≤ absoluteRing σ z from inf_le_left)
    let y := atParameter τ (show absoluteRing σ z ⊓ absoluteRing σ w ≤ absoluteRing σ w from inf_le_right)
    letI := etale F u h₂
    ∀ (hx : x.comp ρ = (τ.comp σ).comp a) (q : Line x y),
      let p := fromBase hx (restrictLine ρ q)
      let f : Frames (family F u) ((τ.comp σ).comp a) := fun j => (t j).map (τ.comp σ)
      ∃ h, ∀ j, sol p (f j) = transport F u d p h f j := by
  intro x y hx q
  let ζ : K := t (.inr none) (root (-1 : Rˣ) b).val
  let P (i : I) : K := t (.inr (some i)) (root (u i) (b + 1)).val
  have he : ζ ^ (2 ^ b : ℕ) = -1 := by
    refine (root_val (-1 : Rˣ) b (a := a) (t (.inr none))).trans ?_
    change a (-1 : R) = -1
    simp
  have hr (i : I) : P i ^ (2 ^ (b + 1) : ℕ) = a (u i) :=
    root_val (u i) (b + 1) (a := a) (t (.inr (some i)))
  have hp := principal_on_path τ F u h₂ wild₀ hν hv hz hw ρ g H hg zero ζ he P
    (fun i => by rw [hr, hP]) d hd
  exact moveBase F u h₂ hx (restrictLine ρ q) (τ (σ ζ)) (fun i => τ (σ (P i))) d
    (fun f h₁ h₂ => hp f h₁ h₂ q) (fun j => (t j).map (τ.comp σ)) rfl (fun i => rfl)

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
