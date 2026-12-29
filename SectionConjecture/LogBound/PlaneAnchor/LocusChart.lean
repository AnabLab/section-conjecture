import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn
import OAI.NumberTheory.Transcendence.Geo.Along.An

/-!
# The plane locus and the points of the Cartesian fibre

The topology of the total space gives continuity of the inverse on every
fibre. The identification records the coordinates pulled back by the
chosen Cartesian arrow, as needed to lift the original paths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry Topology Set

variable {R : Type} [CommRing R] {V : SchFT R} {Y : SchFT ℂ} {σ : R →+* ℂ}
  (b : SFT.Cart (Sp.map σ) Y V)
  (h : (Sp.map σ).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt σ)
  (x y : Γ(V.X, ⊤))
  (emb : IsEmbedding (fun u : V.X.pt ℂ => (V.π.pt u, u.evalΓ x, u.evalΓ y)))

include emb in
/-- Simultaneous lifts of the parameters and coordinates are continuous,
even if the chosen paths go through critical points of a projection. -/
theorem continuous_plane_points {T : Type*} [TopologicalSpace T] (v : T → V.X.pt ℂ)
    (hs : Continuous fun t => V.π.pt (v t))
    (hx : Continuous fun t => (v t).evalΓ x)
    (hy : Continuous fun t => (v t).evalΓ y) : Continuous v :=
  emb.continuous_iff.mpr (hs.prodMk (hx.prodMk hy))

include b h emb in
/-- Work with the precise zero locus used for the charts, with its subspace topology. -/
theorem locus_chart (Z : Set (ℂ × ℂ))
    (image : ∀ z : ℂ × ℂ, z ∈ Z ↔ ∃ v : V.pt (Sp.pt σ),
      v.val.evalΓ x = z.1 ∧ v.val.evalΓ y = z.2) :
    ∃ e : ↥Z ≃ₜ Y.pt (Sp.pt (RingHom.id ℂ)), ∀ z : Z,
      ((e z).val.evalΓ (b.hom.appTop.hom x), (e z).val.evalΓ (b.hom.appTop.hom y)) =
        z.val := by
  have point (z : Z) := (image z.val).mp z.property
  choose v hx hy using point
  have hv : Continuous v := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    apply continuous_plane_points x y emb
    · exact (continuous_const (y := Sp.pt σ)).congr fun z => (v z).property.symm
    · simpa only [Function.comp_apply, hx] using continuous_subtype_val.fst
    · simpa only [Function.comp_apply, hy] using continuous_subtype_val.snd
  let c : V.pt (Sp.pt σ) → Z := fun u =>
    ⟨(u.val.evalΓ x, u.val.evalΓ y), (image _).mpr ⟨u, rfl, rfl⟩⟩
  have hc : Continuous c := by
    have he := (emb.continuous.comp
      (continuous_subtype_val (p := fun w => V.π.pt w = Sp.pt σ))).snd
    exact he.subtype_mk _
  have left : Function.LeftInverse c v :=
    fun z => Subtype.ext (Prod.ext (hx z) (hy z))
  have right : Function.RightInverse c v := by
    intro u
    apply Subtype.ext
    apply emb.injective
    exact Prod.ext ((v (c u)).property.trans u.property.symm)
      (Prod.ext (hx (c u)) (hy (c u)))
  let d : ↥Z ≃ₜ V.pt (Sp.pt σ) := ⟨⟨v, c, left, right⟩, hv, hc⟩
  refine ⟨d.trans (b.ptHomeo h).symm, fun z => ?_⟩
  have key := (b.ptHomeo h).apply_symm_apply (d z)
  change ((b.ptHomeo h ((b.ptHomeo h).symm (d z))).val.evalΓ x,
    (b.ptHomeo h ((b.ptHomeo h).symm (d z))).val.evalΓ y) = _
  rw [key]
  exact Prod.ext (hx z) (hy z)

end SectionConjecture.LogBound.PlaneTest
