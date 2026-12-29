import SectionConjecture.LogBound.MarkedCharts.ProjectedRoots
import SectionConjecture.LogBound.MarkedCharts.FractionFrames
import SectionConjecture.LogBound.PeriodFlags.TorusRoute

/-!
# The Kummer tests in a pair of actual frames

Choose the long root labels before the band. All the system factors
follow the prescribed path in the parameter ring. In the target fibre
compare the carried labels with the local logarithms, on the projection
of that same path to the Hall.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink EtalePathAction PeriodLemmas.Kummer
open LevelTorsors TorusCharts.LevelMarkings

variable {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    {H : Hall} {I N J : Type} {ι : N → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {b : ℕ} (F : ∀ n, Torsor R (GL (ι n) (ZMod (2 ^ (b + 1)))))
    (u : I → Rˣ) (σ : H.A →+* R) {x y : R →+* ℂ} {s t : H.Mark}
    (hx : x.comp σ = H.eval s) (hy : y.comp σ = H.eval t) (γ : Line x y)

set_option maxHeartbeats 400000 in
/-- Keep the given system solutions, and extend them to the source
and local target frames. The middle frame is carried from the source.
The resulting two target endpoints meet the root and generator tests
for the marked jet at every shorter level. -/
theorem projected_frames (h₂ : IsUnit (2 : R))
    (sel : J → I) (v : J → H.Aˣ) (hv : ∀ j, (u (sel j) : R) = σ (v j))
    (z : J → C(H.Mark, ℂ)) (hz : ∀ j w, Complex.exp (z j w) = H.eval w (v j))
    (compat : ∀ j k, sel j = sel k → z j s = z k s ∧ z j t = z k t)
    (source : ∀ n, Sol x (F n).A) (localFrame : ∀ n, Sol y (F n).A) :
    letI := etale F u h₂
    let q := Tangent.send σ hx hy γ
    ∃ (f : Frames (family F u) x) (g k : Frames (family F u) y),
      (∀ n, f (.inl n) = source n ∧ k (.inl n) = localFrame n) ∧
      (∀ i, sol γ (f i) = g i) ∧
      ∀ (l : ℕ) (hl : l ≤ b + 1),
        let a := (roots F u y).atLevel hl g
        let c := (roots F u y).atLevel hl k
        (c.ζ : ℂ) = fraction 2 l tau ∧
        (∀ j, (c.r (sel j) : ℂ) = fraction 2 l (z j t)) ∧
        (cover 2 (1 : H.Aˣ) l).Moves q (fraction 2 l tau) (a.ζ : ℂ) ∧
        (∀ j, (cover 2 (v j) l).Moves q (fraction 2 l (z j s)) (a.r (sel j) : ℂ)) ∧
        c.ratio a = Units.map (PadicInt.toZModPow (p := 2) l).toMonoidHom (scale 2 q) ∧
        ∀ j, c.offsets a (sel j) = PadicInt.toZModPow l (shift 2 (v j) (z j s) (z j t) q) := by
  letI := etale F u h₂
  let q := Tangent.send σ hx hy γ
  obtain ⟨f, hf, logs⟩ := fraction_frames F u x source sel (fun j => z j s)
    (fun j => by rw [hz, hv]; exact (RingHom.congr_fun hx (v j)).symm)
    (fun j k h => (compat j k h).1)
  obtain ⟨k, hk, ref⟩ := fraction_frames F u y localFrame sel (fun j => z j t)
    (fun j => by rw [hz, hv]; exact (RingHom.congr_fun hy (v j)).symm)
    (fun j k h => (compat j k h).2)
  let g : Frames (family F u) y := fun i => sol γ (f i)
  refine ⟨f, g, k, fun n => ⟨hf n, hk n⟩, fun _ => rfl, ?_⟩
  intro l hl a c
  obtain ⟨hζ, hr⟩ := logs l hl
  obtain ⟨hζ', hr'⟩ := ref l hl
  obtain ⟨move, rootsMove⟩ := projected_roots F u σ hx hy γ h₂ hl sel v hv f g (fun _ => rfl)
  rw [hζ] at move
  have test (j) : (cover 2 (v j) l).Moves q (fraction 2 l (z j s)) (a.r (sel j) : ℂ) := by
    rw [← hr j]
    exact rootsMove j
  refine ⟨hζ', hr', move, test, ?_⟩
  exact PeriodFlags.forward_roots (s := s) (t := t) q sel hz c a hζ' hr' move test

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
