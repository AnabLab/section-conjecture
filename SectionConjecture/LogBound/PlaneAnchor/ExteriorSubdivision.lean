import SectionConjecture.LogBound.PlaneAnchor.ArcEndpoints
import SectionConjecture.LogBound.PlaneAnchor.ExteriorAffine
import SectionConjecture.LogBound.PlaneAnchor.LocalForm

/-!
# One subdivision of the projective exterior in two pencils

In trperiod, Lemma `lem:gen`, C2.12–15, take the affine coordinates on the
central curve before choosing the discs. Both pencils use the same path
and the given endpoint sections. The equality of the numerator functions
on the face suffices even when the free coefficients are far apart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry Filter Topology
open OAI.NumberTheory.Transcendence.Analytic
open scoped unitInterval

variable {d : ℕ} {R S : Type} [CommRing R] [NormedAddCommGroup S] [NormedSpace ℂ S]
    {e : S → R →+* ℂ} {a b : Terms d → R} {p : S} {g : Terms d → ℂ}

local notation "F" => (analyticPencil e a b)
local notation "par" => (S × (Terms d → ℂ) × ℂ)

/-- Regularity of the entire equation, including at the two terminal seams. -/
theorem analytic_face (he : ∀ r, AnalyticAt ℂ (fun y => e y r) p)
    (k : Terms d → ℂ) (z : ℂ × ℂ) :
    AnalyticAt ℂ (F).equation ((p, k, 0), z) := by
  have h : (F).equation = fun t => MvPolynomial.eval ![t.2.2, 1, t.2.1]
      (form (localForm e a b t.1)) := funext (localForm_chart (e := e) (a := a) (b := b))
  rw [h]
  exact analytic_form (c := fun t : par × ℂ × ℂ => localForm e a b t.1)
    (x := fun t => t.2.1) (y := fun t => t.2.2)
    (fun i => (localForm_analytic (g := k) he i).comp_of_eq analyticAt_fst rfl)
    (analyticAt_fst.comp analyticAt_snd) (analyticAt_snd.comp analyticAt_snd)

variable [FiniteDimensional ℂ S] {N J : Type} [Finite J] {v : N → Fin 3 → ℂ}

/-- The two affine coordinates of the projective point used on both sides. -/
def exteriorXY (x : CP (Fin 3)) : ℂ × ℂ :=
  (PSpace.normVec 1 x 2, PSpace.normVec 1 x 0)

theorem exteriorXY_of_rep {x : CP (Fin 3)} {z : ℂ × ℂ} (h : PSpace.InChart x 1)
    (hz : PSpace.Rep x ![z.2, 1, z.1]) : exteriorXY x = z := by
  apply Prod.ext
  · simpa [exteriorXY] using hz.mul_normVec h 2
  · simpa [exteriorXY] using hz.mul_normVec h 0

/-- The cuts and the analogue of each endpoint are chosen only once.
In particular a closed component can use the same section at both ends. -/
theorem exterior_subdivision (h : NodalForm (e p ∘ a) v)
    (he : ∀ r, AnalyticAt ℂ (fun y => e y r) p)
    {A : J → par × ℂ × ℂ → ℂ}
    (hA : ∀ j k w, AnalyticAt ℂ (A j) ((p, k, 0), w))
    (face : ∀ j y k w, A j ((y, k, 0), w) = A j ((y, 0, 0), w))
    (γ : C(I, CP (Fin 3)))
    (mem : ∀ t, γ t ∈ (model (e p ∘ a)).image (Sp.pt (RingHom.id ℂ)))
    (aff : ∀ t, PSpace.InChart (γ t) 1)
    (reg : ∀ t i, ¬ PSpace.Rep (γ t) (v i))
    (l r : Arc.Endpoint F p g) (hl : l.moving (p, g, 0) = exteriorXY (γ 0))
    (hr : r.moving (p, g, 0) = exteriorXY (γ 1)) :
    ∃ H : Arc.Chain (F).equation A (fun y => y.2.2) (p, g, 0) (p, 0, 0)
      (fun t => exteriorXY (γ t)), H.PairedVertices l r := by
  obtain ⟨z, hz⟩ := exterior_coordinates h γ mem aff reg
  have eq : (fun t => exteriorXY (γ t)) = ⇑z :=
    funext fun t => exteriorXY_of_rep (aff t) (hz t).1
  rw [eq]
  exact Arc.paired_chain z.continuous (fun t => (hz t).2.1) (fun t => (hz t).2.2)
    (fun k _ t => analytic_face he k (z t)) (fun k _ t j => hA j k (z t))
    (fun _ j => Eventually.of_forall fun t => face j t.1.1 t.1.2 t.2)
    l r (hl.trans (congrFun eq 0)) (hr.trans (congrFun eq 1))

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
