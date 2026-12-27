import SectionConjecture.LogBound.TraceCharts.OnCover
import SectionConjecture.LogBound.TraceCharts.MovingVertices

/-!
# Moving vertices above the actual trace domain

Trmark 437–466. Use the growth bound on the finite algebra of the cover
and the units separating the centres from the other holes. The resulting
radius applies on the whole trace domain for every choice of coordinates
and every sheet, before choosing the level.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.PeriodBoxes.Cut

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory
open Vertical Trace TraceRows TraceCharts Polynomial

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ}
  (q : Origin A g) {ι : Type} [Fintype ι] (V : ι → Cut A) (hg : 0 < g) (i : ι)
  {R T E : Type} [CommRing R] [CommRing T] [CommRing E] [Algebra R[X] T]
  [Algebra.Etale R[X] T] {J : Type} [Finite J]

theorem moving_vertices {f : Γ((model A).alg.X, (V i).locus) →+* E} (hf : f.Finite)
    (ev : T →+* R) (he : ev.comp (algebraMap R[X] T) = evalRingHom 0)
    (incl : R →+* E) (π : T →+* E) (hπ : π = incl.comp ev)
    (c : J → T) (holes : Finset T)
    (clear : ∀ j, ∀ t ∈ holes, t ≠ c j → IsUnit (π (c j) - π t)) :
    ∃ B ≥ (1 : ℝ), ∃ Q : ℝ → (T →+* ℂ) → Prop, Growth Q ∧
      ∀ (u : Coordinates A (2 * g)) (L : ℝ), 0 ≤ L →
        ∀ z ∈ ((divisors q V hg).sections u).region.domain L,
        ∀ φ : E →+* ℂ, (∀ t, φ (f t) = ((model A).exp (base F ℂ) (q.lie z)).val.eval
          ((model A).alg.X.rawOf (V i).locus t)) →
        ∃ b : ℂ → T →+* ℂ, b 0 = φ.comp π ∧
          ∀ s : ℂ, ‖s‖ < Real.exp (-B * (1 + L)) →
            (∀ a, b s (algebraMap R[X] T a) = eval₂ (φ.comp incl) s a) ∧
            (∀ t, AnalyticAt ℂ (fun z => b z t) s) ∧ Q L (b s) ∧ VertexBounds c holes B L (b s) := by
  let P (L : ℝ) (φ : E →+* ℂ) := ∃ (u : Coordinates A (2 * g)) (z : Space g),
    z ∈ ((divisors q V hg).sections u).region.domain L ∧
    ∀ t, φ (f t) = ((model A).exp (base F ℂ) (q.lie z)).val.eval
      ((model A).alg.X.rawOf (V i).locus t)
  have hp : Growth P := by
    intro a
    obtain ⟨B, hB, h⟩ := algebra_le q V hg i hf a
    refine ⟨B, hB, fun L hL φ hφ => ?_⟩
    obtain ⟨u, z, hz, hφ⟩ := hφ
    exact h u L hL z hz φ hφ
  obtain ⟨B, hB, Q, hQ, h⟩ := EtaleLift.moving_vertices ev he incl hp c holes
    (fun j t ht hn => by simpa only [hπ, RingHom.comp_apply, map_sub] using clear j t ht hn)
  refine ⟨B, hB, Q, hQ, fun u L hL z hz φ hφ => ?_⟩
  rw [hπ, ← RingHom.comp_assoc]
  exact h L hL φ ⟨u, z, hz, hφ⟩

end SectionConjecture.LogBound.PeriodBoxes.Cut
