import SectionConjecture.LogBound.PlaneAnchor.PlaneRatioCharts
import SectionConjecture.LogBound.PlaneAnchor.PlaneCart
import OAI.NumberTheory.Transcendence.Geo.An.Arrow
import OAI.NumberTheory.Transcendence.Geo.An.CP
import OAI.NumberTheory.Transcendence.Geo.Along.An

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry

/-- Read the affine coordinates and the finite complement at infinity on
the original marked fibre, using the same projection to the plane. -/
theorem projective_reading {R : Type} [CommRing R] [IsNoetherianRing R] {d : ℕ}
    (a : Terms d → R) (s : R →+* ℂ)
    (fin : Set.Finite {x : (model (s ∘ a)).sft.ratPt |
      x.val.support ∉ (model (s ∘ a)).j ⁻¹ᵁ PSpace.chart (1 : Fin 3)}) :
    ∃ j : C((model a).sft.pt (Sp.pt s), (PSpace (Fin 3)).pt ℂ),
      Function.Injective j ∧ Set.Finite {p | ¬ PSpace.InChart (j p) 1} ∧
      (∀ p v, PSpace.Rep (j p) v → MvPolynomial.eval₂ s v (form a) = 0) ∧
      ∀ z : (patch a 1).pt (Sp.pt s), PSpace.Rep (j ((incl a 1).an _ z))
        ![z.val.evalΓ (ratio a 1 0), 1, z.val.evalΓ (ratio a 1 2)] := by
  let j : C((model a).sft.pt (Sp.pt s), (PSpace (Fin 3)).pt ℂ) :=
    ⟨fun p => (model a).j.pt p.val, (model a).j.continuous_pt.comp continuous_subtype_val⟩
  have hj (p : (model a).sft.pt (Sp.pt s)) : j p = (model a).j.pt p.val := rfl
  refine ⟨j, (model a).injective_incl _, ?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := plane_cart s a (s ∘ a) (fun _ => rfl)
    have hb : (Sp.map s).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt s := by
      rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
    let e := g.ptHomeo hb
    have he (x : (model (s ∘ a)).sft.ratPt) :
        j (e x) = (model (s ∘ a)).j.pt x.val := by
      rw [hj, hg, Scheme.pt.pt_comp]
      rfl
    refine (fin.image e).subset fun p hp => ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    change ¬ PSpace.InChart (j p) 1 at hp
    rw [← e.apply_symm_apply p, he, PSpace.inChart_iff, Scheme.pt.support_pt] at hp
    exact hp
  · intro p v h
    have := (point_iff a (Sp.pt s) h).mp ⟨p, rfl⟩
    rwa [Sp.toRingHom_pt] at this
  · intro z
    have hi := inChart_patch a z.val
    have hv : ![z.val.evalΓ (ratio a 1 0), 1, z.val.evalΓ (ratio a 1 2)] =
        PSpace.normVec 1 ((model a).j.pt ((incl a 1).hom.pt z.val)) := by
      funext k
      fin_cases k
      · exact eval_ratio_norm a z.val 0
      · exact hi.normVec_self.symm
      · exact eval_ratio_norm a z.val 2
    rw [hv]
    exact hi.rep

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
