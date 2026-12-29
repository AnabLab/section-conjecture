import SectionConjecture.LogBound.PlaneAnchor.ArcOrigin
import SectionConjecture.LogBound.PlaneAnchor.ExteriorSubdivision

/-!
# Use the same endpoint section twice on each component loop

For trperiod, Lemma `lem:gen`, C2.12–15. A closed loop in the affine
part of the normalized component need not start on a seam. Choose the
analytic vertex over its base point once for both ends, so both chains
satisfy the closed vertex test of `component_rows`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Analytic
open scoped unitInterval

variable {d : ℕ} {R S : Type} [CommRing R] [NormedAddCommGroup S] [NormedSpace ℂ S]
    [FiniteDimensional ℂ S] {N J : Type} [Finite J] {v : N → Fin 3 → ℂ}
    {e : S → R →+* ℂ} {a b : Terms d → R} {p : S} {g : Terms d → ℂ}

local notation "F" => (analyticPencil e a b)
local notation "par" => (S × (Terms d → ℂ) × ℂ)

/-- Each of the two paired subdivisions closes with equality of
sections, even at parameters where the transported base point moves. -/
theorem closed_subdivision (h : NodalForm (e p ∘ a) v)
    (he : ∀ r, AnalyticAt ℂ (fun y => e y r) p)
    {A : J → par × ℂ × ℂ → ℂ}
    (hA : ∀ j k w, AnalyticAt ℂ (A j) ((p, k, 0), w))
    (face : ∀ j y k w, A j ((y, k, 0), w) = A j ((y, 0, 0), w))
    (γ : C(I, CP (Fin 3))) (closed : γ 0 = γ 1)
    (mem : ∀ t, γ t ∈ (model (e p ∘ a)).image (Sp.pt (RingHom.id ℂ)))
    (aff : ∀ t, PSpace.InChart (γ t) 1)
    (reg : ∀ t i, ¬ PSpace.Rep (γ t) (v i)) :
    ∃ (l : Arc.Endpoint F p g) (H : Arc.Chain (F).equation A (fun y => y.2.2)
        (p, g, 0) (p, 0, 0) (fun t => exteriorXY (γ t))),
      H.PairedVertices l l ∧
      H.first l.moving l.moving 0 = H.first l.moving l.moving (Fin.last H.n) ∧
      H.second l.reference l.reference 0 = H.second l.reference l.reference (Fin.last H.n) := by
  obtain ⟨z, hz⟩ := exterior_coordinates h γ mem aff reg
  obtain ⟨l, hl, -⟩ := Arc.arc_origin («F» := F) (p := p) (g := g) (z := z 0)
    (hz 0).2.1 (hz 0).2.2 (analytic_face he g _) (analytic_face he 0 _)
  have start := hl.trans (exteriorXY_of_rep (aff 0) (hz 0).1).symm
  obtain ⟨H, pair⟩ := exterior_subdivision h he hA face γ mem aff reg l l
    start (start.trans (congrArg exteriorXY closed))
  exact ⟨l, H, pair, (H.first_ends l l).1.trans (H.first_ends l l).2.symm,
    (H.second_ends l l).1.trans (H.second_ends l l).2.symm⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
