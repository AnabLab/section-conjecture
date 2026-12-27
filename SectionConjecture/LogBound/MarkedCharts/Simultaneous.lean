import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import SectionConjecture.LogBound.MarkedCharts.LevelFactors

/-!
# Simultaneous transport from a connected parameter ring

Trmark 397–425. Both evaluations of a solution in a connected
parameter ring are joined by the same path for every finite étale
algebra. In particular this includes all the systems, the generator,
and the coordinate covers in one level tuple.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems TorusCharts.LevelMarkings EtalePathAction

variable {R S : Type} [CommRing R] [CommRing S]

section Projection
variable (σ : R →+* S) (x y : S →+* ℂ)

private theorem map_pt (φ : R →+* S) (w : S →+* ℂ) :
    (Sp.map φ).pt (Sp.pt w) = Sp.pt (w.comp φ) := by
  rw [Sp.map_pt, Sp.toRingHom_pt]

/-- Project one chosen path from the common ring of parameters. -/
def restrictLine (φ : R →+* S) {u v : S →+* ℂ} (g : Line u v) :
    Line (u.comp φ) (v.comp φ) :=
  Curves.Paths.mapEtalePath (Sp.map φ) (map_pt φ u) (map_pt φ v) g

/-- Projecting at a vertex and then to its base gives exactly the
projection along the composite map into the parameter ring. -/
theorem restrictLine_comp {A : Type} [CommRing A] (f : A →+* R)
    (g : Line x y) :
    restrictLine f (restrictLine σ g) = restrictLine (σ.comp f) g :=
  mapEtalePath_comp_of_eq (Sp.map σ) (Sp.map f) (Sp.map (σ.comp f)) (Sp.map_comp σ f)
    g (map_pt σ x) (map_pt σ y) (map_pt f (x.comp σ)) (map_pt f (y.comp σ))
    (map_pt (σ.comp f) x) (map_pt (σ.comp f) y)

end Projection

variable [ConnectedSpace (PrimeSpectrum R)] [ConnectedSpace (PrimeSpectrum S)]
    (σ : R →+* S) (x y : S →+* ℂ)

/-- Every finite étale section over the parameter ring is transported
by the projection of any one path chosen there. -/
theorem restrictLine_sol (g : Line x y)
    (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
    (s : Sol σ A) : sol (restrictLine σ g) (s.map x) = s.map y := by
  have eq : restrictLine σ g = Curves.Paths.mapEtalePath (Sp.map σ) (map_pt σ x) (map_pt σ y) g := rfl
  rw [eq]
  let a : Sol x S := ⟨x, fun _ => rfl⟩
  have e := EtalePathAction.natural σ (map_pt σ x) (map_pt σ y) s.toRingHom
    (RingHom.ext fun r => s.commutes r) g (s.map x) a rfl
  rw [EtalePathAction.self] at e
  exact Sol.ext fun r => DFunLike.congr_fun e r

/-- A single path works for the whole diagram. A domain of convergent
series with the two evaluations is one possible parameter ring. -/
theorem simultaneous :
    ∃ p : Line (x.comp σ) (y.comp σ),
      ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
        (s : Sol σ A), sol p (s.map x) = s.map y := by
  obtain ⟨g⟩ : Nonempty (Line x y) := EtSite.path_nonempty ..
  exact ⟨restrictLine σ g, restrictLine_sol σ x y g⟩

open VolumeComparison Puiseux

/-- One path for all series solutions on the same root cover. Restrict
to the intersection of the two convergence rings. In particular neither
evaluation is applied to unrestricted formal Laurent series. -/
theorem simultaneous_series {J K W : Type} [Fintype J] [Field K]
    [NormedField W] [CompleteSpace W] (φ : K →+* W) (τ : W →+* ℂ) (z w : J → W)
    (f : R →+* Puiseux J K) (hz : ∀ a, Absolute φ z (f a)) (hw : ∀ a, Absolute φ w (f a))
    {x₀ x₁ : R →+* ℂ} (h₀ : ∀ a, τ (eval φ z (f a)) = x₀ a)
    (h₁ : ∀ a, τ (eval φ w (f a)) = x₁ a) :
    ∃ p : Line x₀ x₁,
      ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
        (s : Sol f A) (_ : ∀ a, Absolute φ z (s a)) (_ : ∀ a, Absolute φ w (s a))
        (u : Sol x₀ A) (v : Sol x₁ A),
        (∀ a, τ (eval φ z (s a)) = u a) → (∀ a, τ (eval φ w (s a)) = v a) → sol p u = v := by
  have : IsDomain (Puiseux J K) := HodgeBounds.CompositeHeights.coreDomain J K
  let C := absoluteRing φ z ⊓ absoluteRing φ w
  let ρ := f.codRestrict C (fun a => ⟨hz a, hw a⟩)
  let e := τ.comp ((evalRingHom φ z).comp (Subring.inclusion (show C ≤ _ from inf_le_left)))
  let e' := τ.comp ((evalRingHom φ w).comp (Subring.inclusion (show C ≤ _ from inf_le_right)))
  have ex : e.comp ρ = x₀ := RingHom.ext h₀
  have ey : e'.comp ρ = x₁ := RingHom.ext h₁
  subst x₀ x₁
  obtain ⟨p, hp⟩ := simultaneous ρ e e'
  refine ⟨p, ?_⟩
  intro A _ _ _ _ s hs ht u v hu hv
  let t : Sol ρ A := ⟨s.toRingHom.codRestrict C (fun a => ⟨hs a, ht a⟩),
    fun r => Subtype.ext (s.commutes r)⟩
  have eu : t.map e = u := Sol.ext hu
  have ev : t.map e' = v := Sol.ext hv
  rw [← eu, ← ev, hp]

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
