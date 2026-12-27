import SectionConjecture.LogBound.MarkedCharts.NominatedTransport
import SectionConjecture.LogBound.MarkedCharts.NominatedPair

/-!
# Both short readings of the transported geometric markings

Trmark 386–405. Nominate the algebraic sections first. At a finite
place, use the two projections of the chosen paths. Read the short
roots in the resulting full tuples, keeping their common generator.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems TorusCharts.LevelMarkings PadicSchanuel.Radicals
open EtalePathAction (Line)
open TorusActions

variable {K : Type} [Field K] [IsAlgClosed K]
    {R N I : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    {ι : N → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {b l : ℕ} (F : ∀ n, Torsor R (GL (ι n) (ZMod (2 ^ (b + 1))))) (u : I → Rˣ)

open EtalePathAction (sol)

/-- The component formula for a principal path on the given tuple.
At a series chart this is supplied by `nominated_on_path`. -/
def PrincipalAt (h₂ : IsUnit (2 : R)) {x y : R →+* ℂ} (p : Line x y)
    (v : AbsoluteValue ℂ ℝ) (z : I → ℂ) (t : Frames (family F u) x) : Prop :=
  letI := etale F u h₂
  ∀ d : I → ℂˣ, (∀ i, Branch (2 ^ (b + 1)) v (z i) (d i)) →
    ∃ h, ∀ j, sol p (t j) = transport F u d p h t j

/-- Read both short endpoints directly from the geometric path actions
on the long algebraic tuples, without further hypotheses on their slots. -/
theorem nominated_readings (h₂ : IsUnit (2 : R)) {a c : R →+* K}
    (g : ∀ n, Sol a (F n).A) (k : ∀ n, Sol c (F n).A)
    (s : Endpoint (2 ^ l) (fun i => Units.map a.toMonoidHom (u i))) (hl : l ≤ b + 1) :
    ∃ (t : Frames (family F u) a) (t' : Frames (family F u) c)
      (s' : Endpoint (2 ^ l) (fun i => Units.map c.toMonoidHom (u i))),
      s'.ζ = s.ζ ∧ (∀ n, t (.inl n) = g n ∧ t' (.inl n) = k n) ∧
      ∀ (σ : K →+* ℂ) (x y : R →+* ℂ) (p : Line (σ.comp a) x) (q : Line (σ.comp c) y)
        (v : AbsoluteValue ℂ ℝ), IsNonarchimedean v → v 2 = 1 →
      ∀ z r z' r' : I → ℂ, (∀ i, Branch (2 ^ l) v (z i) (r i)) →
        (∀ i, Branch (2 ^ l) v (z' i) (r' i)) →
        (∀ i, σ (a (u i)) * (1 + z i) = x (u i)) →
        (∀ i, σ (c (u i)) * (1 + z' i) = y (u i)) →
      ∀ h : ∀ i, y (u i) = x (u i),
      PrincipalAt F u h₂ p v z (fun j => (t j).map σ) →
      PrincipalAt F u h₂ q v z' (fun j => (t' j).map σ) →
        letI := etale F u h₂
        let f : Frames (family F u) x := fun j => sol p ((t j).map σ)
        let f' : Frames (family F u) y := fun j => sol q ((t' j).map σ)
        let e := (roots F u x).atLevel hl f
        let e' := (overCommon F u h).atLevel hl f'
        (e.ζ : ℂ) = σ (s.ζ : K) ∧ (e'.ζ : ℂ) = σ (s.ζ : K) ∧
        (∀ i, σ (s.r i) * r i = (e.r i : ℂ)) ∧
        (∀ i, σ (s'.r i) * r' i = (e'.r i : ℂ)) := by
  obtain ⟨t, t', s', hs, hsys, H⟩ := nominated_pair F u g k s hl
  refine ⟨t, t', s', hs, hsys, ?_⟩
  intro σ x y p q v hv odd z r z' r' hr hr' hx hy h hp hq
  obtain ⟨δ, ε, hδ, hε, hd, he⟩ := H σ x y p q v hv odd z r z' r' hr hr' hx hy h
  obtain ⟨_, hp'⟩ := hp δ fun i => (hd i).1
  obtain ⟨_, hq'⟩ := hq ε fun i => (hd i).2
  intro f f' e e'
  have ef : f = transport F u δ p hδ (fun j => (t j).map σ) := funext hp'
  have ef' : f' = transport F u ε q hε (fun j => (t' j).map σ) := funext hq'
  dsimp only [e, e']
  rw [ef, ef']
  exact he

section Series

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PadicSchanuel Radicals ArcGates
open HahnSeries (C)
open AlgebraicGeometry Matrix PeriodBounds MarkedSystems
open TorusCharts.LevelMarkings EtalePathAction
variable {J : Type} [Fintype J] [CharZero K]
    {e : J → ℕ+} {v : Option Nat.Primes} {σ : K →+* completedAt v}
    {h : J → ℝ} (τ : completedAt v →+* ℂ)
    {ν : AbsoluteValue ℂ ℝ} {z w : J → completedAt v}

omit [IsAlgClosed K] in
/-- The geometric input for either side of `nominated_readings` on a
projected series path with the given horizontal starting point. -/
theorem PrincipalAt.of_series (h₂ : IsUnit (2 : R))
    (wild₀ : wild v (2 ^ (b + 1)) = 0) (hν : ∀ x, ν (τ x) = ‖x‖)
    (hv : IsNonarchimedean ν) (hz : ∀ j, ‖z j‖ < rad e h j) (hw : ∀ j, ‖w j‖ < rad e h j)
    (ρ : R →+* ↥(absoluteRing σ z ⊓ absoluteRing σ w))
    (g : I → Puiseux J K) (H : ∀ i, Bill e v σ h 0 0 (g i)) (hg : ∀ i, Based (g i))
    (zero : ∀ i, eval σ z (g i) = 0)
    (a : R →+* K) (t : Frames (family F u) a)
    (hP : ∀ i, (ρ (u i)).val = C (a (u i)) * (1 + g i)) :
    let x := atParameter τ (show absoluteRing σ z ⊓ absoluteRing σ w ≤ absoluteRing σ z from inf_le_left)
    let y := atParameter τ (show absoluteRing σ z ⊓ absoluteRing σ w ≤ absoluteRing σ w from inf_le_right)
    ∀ (hx : x.comp ρ = (τ.comp σ).comp a) (q : Line x y),
      PrincipalAt F u h₂ (fromBase hx (restrictLine ρ q)) ν
        (fun i => τ (eval σ w (g i))) (fun j => (t j).map (τ.comp σ)) := by
  intro x y hx q d hd
  exact nominated_on_path τ F u h₂ wild₀ hν hv hz hw ρ g H hg zero a t hP d hd hx q

end Series

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
