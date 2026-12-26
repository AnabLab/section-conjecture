import OAI.AlgebraicGeometry.FunctionFieldBSD.HermitianEndpoint.JacobianSampling.Decompose
import OAI.NumberTheory.Transcendence.Geo.Point.Cart
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import SectionConjecture.Standard.EulerConstancy

/-!
# Jacobi inversion on a curve

* `JacobiInversion.exists_sum_points_eq`: on a smooth projective connected curve `X` over an
  algebraically closed field, with a point `Q`, every class of degree `0` in `Pic(X)` is a sum
  `([P_1] - [Q]) + ⋯ + ([P_n] - [Q])` of classes of points, for every `n > -χ(𝒪_X) = g - 1`.
* `JacobiInversion.exists_euler_one_eq`: for a smooth proper curve with geometrically connected
  fibres over a Noetherian domain, `χ(𝒪)` is the same on all fibres over fields. So the `n` of
  `exists_sum_points_eq` can be chosen uniformly on the fibres.

These are the inputs of Jacobi inversion on the geometric fibres of a relative `Pic⁰`
(`RelPic.RepresentsZero.exists_sum_abel`).
-/

noncomputable section

namespace SectionConjecture.JacobiInversion

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD.Endpoint.Sample (Point decompose)

/-- **Jacobi inversion.** Let `X` be a smooth projective connected curve over an algebraically
closed field `k`, with a point `Q`, and let `n > -χ(𝒪_X) = g - 1`. Every class `p` of degree `0`
in `Pic(X)` is a sum `([P_1] - [Q]) + ⋯ + ([P_n] - [Q])` of classes of points.

The class `p + n·[Q]` has degree `n > g - 1`, so it has a nonzero section by Riemann–Roch
(R. Hartshorne, *Algebraic Geometry*, Springer 1977, IV.1.3; openai/math's
`LineBundle.exists_section_of_degree`). It is therefore the class of an effective divisor of
degree `n`, a sum of `n` points as `k` is algebraically closed (openai/math's
`Endpoint.Sample.decompose`). J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry*
(G. Cornell, J. H. Silverman, eds.), Springer 1986, Theorem 5.1(a), p. 182. -/
theorem exists_sum_points_eq {X : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k]
    [IsIntegral X] (π : X ⟶ Sp k) [Smooth π] [IsProjective π] (hd : Order.krullDim X = 1)
    (Q : Point π) {n : ℕ} (hn : -(1 : X.Line).euler π < n) (p : X.Pic)
    (hp : p.degree π = 0) :
    ∃ P : Fin n → Point π, ∑ i, (X.pic (P i).L - X.pic Q.L) = p := by
  have := IsProjective.isProper π
  obtain ⟨A, hA⟩ := X.pic_surjective (p + n • X.pic Q.L)
  have hdeg : A.degree π = n := by
    have h := congrArg (Scheme.Pic.degreeHom π hd.le) hA
    rw [map_add, map_nsmul, Scheme.Pic.degreeHom_apply, Scheme.Pic.degreeHom_apply,
      Scheme.Pic.degreeHom_apply, Scheme.Pic.degree_pic, Scheme.Pic.degree_pic, hp,
      Q.degree hd.le] at h
    rw [h]
    simp
  obtain ⟨s, hs, hne⟩ := LineBundle.exists_section_of_degree hd.le (L := A) (f := π)
    (by rw [hdeg]; exact hn)
  obtain ⟨P, hP⟩ := decompose π hd n ((LineBundle.nontrivial_sections_iff A).mpr ⟨s, hs, hne⟩)
    hdeg
  have hprod : ∑ i, X.pic (P i).L = X.pic (∏ i, (P i).L) := by
    change _ = X.picHom (Additive.ofMul (∏ i, (P i).L))
    rw [ofMul_prod, map_sum]
    rfl
  refine ⟨P, ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hprod,
    ← (X.pic_eq).mpr hP, hA, add_sub_cancel_right]

/-- **Constancy of `χ(𝒪)` in a family of curves.** Let `𝒳` be a smooth proper curve with
geometrically connected fibres over a Noetherian domain `A`. Then `χ(𝒪)` is the same on the base
changes of `𝒳` to all fields. R. Hartshorne, *Algebraic Geometry*, Springer 1977, III.9.10;
D. Mumford, *Abelian Varieties*, §5, Corollary (b). This restates
`EulerConstancy.exists_euler_fibre_eq` for the Euler characteristic `LineBundle.euler` of the
trivial line bundle. -/
theorem exists_euler_one_eq {A : Type} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    (𝒳 : SFT (Spec (.of A))) [Smooth 𝒳.π] [IsProper 𝒳.π] [GeometricallyConnected 𝒳.π]
    (hd : ∀ z, 𝒳.π.rdim z = 1) :
    ∃ c : ℤ, ∀ (L : Type) [Field L] (t : (Spec (.of A)).pt L),
      (1 : (𝒳.baseChange t.hom).X.Line).euler (𝒳.baseChange t.hom).π = c := by
  have : SmoothOfRelativeDimension 1 𝒳.π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, hd⟩
  obtain ⟨c, hc⟩ := EulerConstancy.exists_euler_fibre_eq (A := A) 𝒳.π
  refine ⟨c, fun L _ t ↦ ?_⟩
  let Y := 𝒳.baseChange t.hom
  have hu : Sp.map t.toRingHom = t.hom := congrArg Scheme.pt.hom (Sp.pt_toRingHom t)
  have h := hc L t.toRingHom Y.X (𝒳.cart t.hom).hom Y.π (by rw [hu]; exact (𝒳.cart t.hom).pb)
  have : Smooth Y.π := inferInstanceAs (Smooth (pullback.snd 𝒳.π t.hom))
  have : GeometricallyConnected Y.π :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) (𝒳.cart t.hom).pb
      inferInstance
  have : ConnectedSpace Y.X := GeometricallyConnected.connectedSpace_of_subsingleton Y.π
  have := Y.π.noetherian_dom
  have hdY (z : Y.X) : Y.π.rdim z = 1 :=
    (Scheme.Hom.rdim_baseChange (IsPullback.of_hasPullback 𝒳.π t.hom) z).trans (hd _)
  have hdim : Order.krullDim Y.X ≤ 1 := by
    rw [← Scheme.topologicalKrullDim_eq, ← Y.π.rdim_eq_dim (Classical.arbitrary Y.X), hdY]
    rfl
  rw [LineBundle.euler, LineBundle.toMod_one, ModSh.euler_dim_one _ _ hdim, h]

end SectionConjecture.JacobiInversion
