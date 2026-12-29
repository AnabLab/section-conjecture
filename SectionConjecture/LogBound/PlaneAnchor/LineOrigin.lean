import SectionConjecture.LogBound.PlaneAnchor.CentralFamily
import OAI.NumberTheory.Transcendence.Geo.An.CP
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-!
# The joining component at the origin is the projective line

The joining line of the restricted family is cartesian over the joining line `S.L` of the plane
spread, and at the marked origin its fibre is the fibre of `S.L` at `s₀`. There `W.onLine`
identifies it, as a set, with the line `s₀ = 0` of the plane, through a continuous map.
Compactness of both sides upgrades this to a homeomorphism with `CP (Fin 2)`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d}

/-- A compact space mapped bijectively onto the joining line, compatibly with a continuous map
to the plane, is homeomorphic to the projective line. -/
theorem nonempty_homeomorph_of_line {X : Type} [TopologicalSpace X] [CompactSpace X]
    (e : X ≃ JoiningSection.Nodes.Line) (f : X → CP (Fin 3)) (hf : Continuous f)
    (h : ∀ w, f w = PSpace.relPt (JoiningSection.Nodes.line (e w))) :
    Nonempty (X ≃ₜ CP (Fin 2)) := by
  have : CompactSpace JoiningSection.Nodes.Line :=
    (PSpace.rel (Fin 2) (Sp ℂ)).π.compactSpace_an _
  have hrel (ι : Type) [Finite ι] :
      Continuous (PSpace.relPt (ι := ι) (S := Sp ℂ) (s := Sp.pt (.id ℂ))) :=
    (PSpace.relSnd ι (Sp ℂ)).continuous_pt.comp continuous_subtype_val
  have hline : Continuous JoiningSection.Nodes.line :=
    ((PSpace.relEmb (Sp ℂ) (Fin.succEmb 2)).an _).continuous
  have hg : Topology.IsClosedEmbedding (PSpace.relPt ∘ JoiningSection.Nodes.line) :=
    ((hrel _).comp hline).isClosedEmbedding
      (PSpace.relPt_injective.comp JoiningSection.Nodes.line_injective)
  have he : Continuous e := by
    rw [hg.isInducing.continuous_iff]
    exact hf.congr h
  exact ⟨((hrel (Fin 2)).comp he).homeoOfEquivCompactToT2
    (f := e.trans (PSpace.relPtEquiv (Fin 2) (Sp.pt (.id ℂ))))⟩

/-- C2.5 of #2721 for trperiod, Lemma `lem:gen`. Read the joining
component at the marked origin of the restricted family. -/
theorem line_origin (r : W.Restriction J) :
    Nonempty (r.I.J.pt (J.seat (J.loc J.zero)) ≃ₜ CP (Fin 2)) := by
  -- `s₀` occurs in the type of `r`, so `r.atZero` cannot be rewritten backwards in place.
  have key : ∀ t : H.Mark, r.p.lift J.zero = t →
      (J.loc J.zero).toRingHom.comp r.p.ψ = (H.loc t).toRingHom := by
    rintro t rfl
    ext a
    rw [r.p.loc_lift]
    rfl
  have hseat : (Sp.map r.p.ψ).pt (J.seat (J.loc J.zero)) = Sp.pt (H.loc s₀).toRingHom := by
    change (Sp.map r.p.ψ).pt (Sp.pt (J.loc J.zero).toRingHom) = _
    rw [Sp.map_pt, Sp.toRingHom_pt, key s₀ r.atZero]
  obtain ⟨e, he⟩ := W.onLine
  have : IsProper S.L.π := IsProjective.isProper _
  have : CompactSpace (S.L.pt (Sp.pt (H.loc s₀).toRingHom)) := S.L.π.compactSpace_an _
  obtain ⟨g⟩ := nonempty_homeomorph_of_line e _
    (((PlaneEquation.model W.a).j.continuous_pt.comp continuous_subtype_val).comp
      ((W.m.hom.an _).continuous.comp (S.ℓ.an _).continuous)) he
  exact ⟨(r.l.ptHomeo hseat).trans g⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
