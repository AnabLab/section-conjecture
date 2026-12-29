import SectionConjecture.LogBound.PlaneAnchor.CurveFibre
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.An.Arrow

/-!
# Dimensions of the two components in the labelled pencil

On the joining line at the original point one knows the projective
parametrization on complex points. Top cohomology detects its analytic
dimension. On each component a section then carries the dimension to
every connected fibre, including points outside the original chart.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Betti Analytic

private theorem dim_le_of_homeo [TracePurity] {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [Plots X] [Plots Y]
    [CompactSpace X] [ConnectedSpace X] [CompactSpace Y]
    (hX : BettiRegular X) (hY : BettiRegular Y)
    {a b : ℕ} (dX : PureDim X a) (dY : PureDim Y b) (e : X ≃ₜ Y) : a ≤ b := by
  by_contra! h
  let f : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  have : Subsingleton (cohom ℚ Y (2 * (a : ℤ))) :=
    cohom_subsingleton_high ℚ hY dY (by omega)
  have : Subsingleton (cohom ℚ X (2 * (a : ℤ))) :=
    (pullH_bijective ℚ f e.symm.isHomeomorph _).injective.subsingleton
  have : Subsingleton ℚ := (compactTrace_bijective ℚ hX dX).surjective.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

variable {T : Scheme.{0}} (V : SFT T) [Smooth V.π]

private theorem fibre_dim_at {s : T.pt ℂ} [PreconnectedSpace (V.pt s)] (v : V.pt s) :
    PureDim (V.pt s) (V.π.rdim v.val.support) := by
  have lc : IsLocallyConstant (fun x : V.pt s => V.π.rdim x.val.support) :=
    fun u => (V.π.isLocallyConstant_rdim u).preimage
      (Scheme.pt.continuous_support.comp continuous_subtype_val)
  intro x
  rw [show V.π.rdim v.val.support = V.π.rdim x.val.support from
    lc.apply_eq_of_preconnectedSpace v x]
  exact V.π.hasDim_an x

/-- A compact smooth fibre homeomorphic to a compact complex curve has
analytic dimension one, without any smoothness hypothesis on the map. -/
theorem dimension_of_curve [TracePurity] {s : T.pt ℂ}
    [CompactSpace (V.pt s)] [ConnectedSpace (V.pt s)]
    {Y : Type} [TopologicalSpace Y] [Plots Y] [CompactSpace Y] [ConnectedSpace Y]
    (hY : BettiRegular Y) (dY : PureDim Y 1) (e : V.pt s ≃ₜ Y) :
    PureDim (V.pt s) 1 := by
  let v : V.pt s := Classical.ofNonempty
  have d := fibre_dim_at V v
  have hV := hY.homeomorph e.symm
  have he := le_antisymm (dim_le_of_homeo hV hY d dY e) (dim_le_of_homeo hY hV dY d e.symm)
  exact he ▸ d

/-- The section can be taken to be the point over the tree attachment
on each of the two components. -/
theorem dimension_along_section [PreconnectedSpace T] (p : SFT.base T ⟶ V)
    {s t : T.pt ℂ} [PreconnectedSpace (V.pt t)] (hs : PureDim (V.pt s) 1) :
    PureDim (V.pt t) 1 := by
  let a (u : T.pt ℂ) := p.an u (SFT.basePt u)
  have lc : IsLocallyConstant (fun z : T => V.π.rdim (p.hom z)) :=
    fun u => (V.π.isLocallyConstant_rdim u).preimage p.hom.continuous
  have e (u : T.pt ℂ) : (a u).val.support = p.hom u.support :=
    Scheme.pt.support_pt _ _
  have he : V.π.rdim (a t).val.support = 1 := by
    rw [e, lc.apply_eq_of_preconnectedSpace t.support s.support, ← e]
    exact (V.π.cdim_an (a s)).symm.trans (hs (a s)).cdim_eq
  exact he ▸ fibre_dim_at V (a t)

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
