import SectionConjecture.LogBound.MarkedCharts.JointPath
import SectionConjecture.LogBound.ArcGates.Principal

/-!
# The actual root sections on the common cover

Trmark 397–425. Use the constant generator and the normalized
radicals in the intersection of the two convergence rings. A
coordinate increment must evaluate to zero at the starting point.
This does not require the sampling variables themselves to vanish.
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
    {h : J → ℝ} {m : ℕ} [NeZero m] (τ : completedAt v →+* ℂ)
    {ν : AbsoluteValue ℂ ℝ} {z w : J → completedAt v}

private theorem principal (wild₀ : wild v m = 0) (hν : ∀ x, ν (τ x) = ‖x‖)
    (hv : IsNonarchimedean ν) (hz : ∀ j, ‖z j‖ < rad e h j) (hw : ∀ j, ‖w j‖ < rad e h j)
    {g : Puiseux J K} (H : Bill e v σ h 0 0 g) (hg : Based g) (zero : eval σ z g = 0)
    (P : K) (d : ℂˣ) (hd : Branch m ν (τ (eval σ w g)) d) :
    let r := C P * (radical m g : Puiseux J K)
    r ^ m = C (P ^ m) * (1 + g) ∧ Absolute σ z r ∧ Absolute σ w r ∧
      τ (eval σ z r) = τ (σ P) ∧ τ (eval σ w r) = τ (σ P) * d := by
  have H₀ : Bill e v σ h 0 (-10 * wild v m) g := by rwa [wild₀, mul_zero]
  have Hr : Bill e v σ h 0 0 (radical m g : Puiseux J K) := by
    simpa [infinity, ne_none_of_wild_eq_zero wild₀] using H₀.radical hg
  have az : Absolute σ z (radical m g : Puiseux J K) := absoluteM_of_lt Hr hz () ()
  have aw : Absolute σ w (radical m g : Puiseux J K) := absoluteM_of_lt Hr hw () ()
  have bz := ArcGates.branch_eval_radical τ wild₀ hν hv H hg hz
  have bw := ArcGates.branch_eval_radical τ wild₀ hν hv H hg hw
  rw [zero, map_zero] at bz
  have b₁ : Branch m ν 0 1 := Branch.of_finite hv
    (by rw [← map_natCast τ, hν, ArcGates.norm_natCast_of_wild (σ := σ) wild₀])
    (by simp) (by simp) (by simp)
  refine ⟨?_, absolute_C P |>.mul az, absolute_C P |>.mul aw, ?_, ?_⟩
  · rw [mul_pow, ← map_pow, radical_pow hg]
  · rw [eval_mul (absolute_C P) az, eval_C, map_mul, bz.unique b₁, mul_one]
  · rw [eval_mul (absolute_C P) aw, eval_C, map_mul, bw.unique hd]

variable {R N I : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    {ι : N → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {b : ℕ} (F : ∀ n, Torsor R (GL (ι n) (ZMod (2 ^ (b + 1))))) (u : I → Rˣ)

/-- A single convergent section of the torsor gives all nominated
starting frames. Use the same translate at the two evaluations. -/
theorem transport_translate {S G : Type} [CommRing S] [Group G]
    {ρ : R →+* S} {x y : S →+* ℂ} (p : Line (x.comp ρ) (y.comp ρ))
    (T : Torsor R G) (s : Sol ρ T.A)
    (hp : sol p (s.map x) = s.map y) (t : Sol (x.comp ρ) T.A) :
    ∃! g : G, (T.pushSol g s).map x = t ∧ (T.pushSol g s).map y = sol p t := by
  obtain ⟨g, hg⟩ := (T.bijective_pushSol (s.map x)).surjective t
  refine ⟨g, ⟨hg, ?_⟩, fun g' h => (T.bijective_pushSol (s.map x)).injective (h.1.trans hg.symm)⟩
  rw [← hg]
  exact (show sol p ((s.map x).comp (T.act g⁻¹).toAlgHom) =
    (s.map y).comp (T.act g⁻¹).toAlgHom by rw [sol_comp, hp]).symm

/-- Evaluate on a subring of absolutely convergent series. -/
def atParameter {B : Subring (Puiseux J K)} (hz : B ≤ absoluteRing σ z) :
    B →+* ℂ :=
  τ.comp ((evalRingHom σ z).comp (Subring.inclusion hz))

/-- Use the normalized power sections on the projection of a chosen
path of the common convergence ring. Both the generator and the
coordinate multipliers are then fixed across all the vertex maps. -/
theorem principal_on_path (h₂ : IsUnit (2 : R))
    (wild₀ : wild v (2 ^ (b + 1)) = 0) (hν : ∀ x, ν (τ x) = ‖x‖)
    (hv : IsNonarchimedean ν) (hz : ∀ j, ‖z j‖ < rad e h j) (hw : ∀ j, ‖w j‖ < rad e h j)
    (ρ : R →+* ↥(absoluteRing σ z ⊓ absoluteRing σ w))
    (g : I → Puiseux J K) (H : ∀ i, Bill e v σ h 0 0 (g i)) (hg : ∀ i, Based (g i))
    (zero : ∀ i, eval σ z (g i) = 0)
    (ζ : K) (hζ : ζ ^ (2 ^ b : ℕ) = -1) (P : I → K)
    (hP : ∀ i, (ρ (u i)).val = C (P i ^ (2 ^ (b + 1) : ℕ)) * (1 + g i))
    (d : I → ℂˣ) (hd : ∀ i, Branch (2 ^ (b + 1)) ν (τ (eval σ w (g i))) (d i)) :
    let x := atParameter τ (show absoluteRing σ z ⊓ absoluteRing σ w ≤ absoluteRing σ z from inf_le_left)
    let y := atParameter τ (show absoluteRing σ z ⊓ absoluteRing σ w ≤ absoluteRing σ w from inf_le_right)
    letI := etale F u h₂
    ∀ t : Frames (family F u) (x.comp ρ),
      τ (σ ζ) = ((roots F u (x.comp ρ)).long t).ζ →
      (∀ i, τ (σ (P i)) = ((roots F u (x.comp ρ)).long t).r i) →
      ∀ q : Line x y,
      ∃ (hd' : ∀ i, Units.map (x.comp ρ).toMonoidHom (u i) *
        d i ^ (2 ^ (b + 1) : ℕ) = Units.map (y.comp ρ).toMonoidHom (u i)),
        ∀ j, sol (restrictLine ρ q) (t j) =
          transport F u d (restrictLine ρ q) hd' t j := by
  intro x y t ht ht' q
  have : IsDomain (Puiseux J K) := HodgeBounds.CompositeHeights.coreDomain J K
  let B := absoluteRing σ z ⊓ absoluteRing σ w
  let c : B := ⟨C ζ, absolute_C _, absolute_C _⟩
  have hc : c ^ (2 ^ b : ℕ) = -1 := by
    apply Subtype.ext
    change C ζ ^ (2 ^ b : ℕ) = (-1 : Puiseux J K)
    rw [← map_pow, hζ, map_neg, map_one]
  have hx : x c = τ (σ ζ) := congrArg τ (eval_C _)
  have hy : y c = τ (σ ζ) := congrArg τ (eval_C _)
  have hp (i : I) := principal τ wild₀ hν hv hz hw (H i) (hg i) (zero i) (P i) (d i) (hd i)
  let r (i : I) : B := ⟨C (P i) * (radical (2 ^ (b + 1)) (g i) : Puiseux J K),
    (hp i).2.1, (hp i).2.2.1⟩
  have hr (i : I) : r i ^ (2 ^ (b + 1) : ℕ) = ρ (u i) :=
    Subtype.ext ((hp i).1.trans (hP i).symm)
  have rx (i : I) : x (r i) = τ (σ (P i)) := (hp i).2.2.2.1
  have ry (i : I) : y (r i) = x (r i) * d i := by
    rw [rx]
    exact (hp i).2.2.2.2
  have hpow (i : I) : Units.map (x.comp ρ).toMonoidHom (u i) *
      d i ^ (2 ^ (b + 1) : ℕ) = Units.map (y.comp ρ).toMonoidHom (u i) := by
    apply Units.ext
    change x (ρ (u i)) * (d i : ℂ) ^ (2 ^ (b + 1) : ℕ) = y (ρ (u i))
    rw [← hr, map_pow, map_pow, ry, mul_pow]
  exact ⟨hpow, level_on_path ρ x y F u h₂ t d hpow c hc (hx.trans ht)
    (hy.trans hx.symm) r hr (fun i => (rx i).trans (ht' i)) ry
      (restrictLine ρ q) (restrictLine_sol ρ x y q)⟩

/-- Construct the power sections on the same parameter ring as the
system solutions. Every principal choice at the endpoint is thus
realized by one path, also on the generator and all tested maps. -/
theorem principal_path (h₂ : IsUnit (2 : R))
    (wild₀ : wild v (2 ^ (b + 1)) = 0) (hν : ∀ x, ν (τ x) = ‖x‖)
    (hv : IsNonarchimedean ν) (hz : ∀ j, ‖z j‖ < rad e h j) (hw : ∀ j, ‖w j‖ < rad e h j)
    (ρ : R →+* ↥(absoluteRing σ z ⊓ absoluteRing σ w))
    (g : I → Puiseux J K) (H : ∀ i, Bill e v σ h 0 0 (g i)) (hg : ∀ i, Based (g i))
    (zero : ∀ i, eval σ z (g i) = 0)
    (ζ : K) (hζ : ζ ^ (2 ^ b : ℕ) = -1) (P : I → K)
    (hP : ∀ i, (ρ (u i)).val = C (P i ^ (2 ^ (b + 1) : ℕ)) * (1 + g i))
    (d : I → ℂˣ) (hd : ∀ i, Branch (2 ^ (b + 1)) ν (τ (eval σ w (g i))) (d i)) :
    let x := atParameter τ (show absoluteRing σ z ⊓ absoluteRing σ w ≤ absoluteRing σ z from inf_le_left)
    let y := atParameter τ (show absoluteRing σ z ⊓ absoluteRing σ w ≤ absoluteRing σ w from inf_le_right)
    letI := etale F u h₂
    ∀ t : Frames (family F u) (x.comp ρ),
      τ (σ ζ) = ((roots F u (x.comp ρ)).long t).ζ →
      (∀ i, τ (σ (P i)) = ((roots F u (x.comp ρ)).long t).r i) →
      ∃ (hd' : ∀ i, Units.map (x.comp ρ).toMonoidHom (u i) *
        d i ^ (2 ^ (b + 1) : ℕ) = Units.map (y.comp ρ).toMonoidHom (u i))
        (p : Line (x.comp ρ) (y.comp ρ)),
        (∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
          (s : Sol ρ A), sol p (s.map x) = s.map y) ∧
        ∀ j, sol p (t j) = transport F u d p hd' t j := by
  intro x y t ht ht'
  have : IsDomain (Puiseux J K) := HodgeBounds.CompositeHeights.coreDomain J K
  obtain ⟨q⟩ : Nonempty (Line x y) := EtSite.path_nonempty ..
  obtain ⟨hpow, formula⟩ := principal_on_path τ F u h₂ wild₀ hν hv hz hw ρ g H hg zero
    ζ hζ P hP d hd t ht ht' q
  exact ⟨hpow, restrictLine ρ q, restrictLine_sol ρ x y q, formula⟩

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
