import SectionConjecture.Standard.AbelRestriction.Construction
import SectionConjecture.Standard.PointedAlbanese
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Marked
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Lines
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Neutral

/-!
# The universal family of `Pic⁰` as a pullback of a Mumford bundle

For a pointed curve `(Y, q)` with Abel map `α : Y → D = Pic⁰_Y`, the universal family on `Y × D`
is the pullback along `α × 1` of the Mumford bundle `m^*M − p₁^*M − p₂^*M` of a line bundle `M`
on `D`, namely `M = O(−Θ)` (J. S. Milne, *Jacobian Varieties*, Remark 6.10(b)).
-/

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore (star Lines specializeLine restrictLine
  normalize RepresentsZero)

namespace SectionConjecture.JacobianExistence

/-- **Standard result.** For a smooth proper geometrically connected curve `Y` over a field
with a rational point `q`, let `P` on `Y × D` be the universal family of `D = Pic⁰_Y` rigidified
at `q`. There is a line bundle class `M` on `D` whose Mumford bundle pulls back along the Abel
map in the first factor to `P`.

The section `s` cuts out the diagonal, so `F` represents `O(Δ)`. The equality `hα` identifies
`(1 × α)^* P` with `O(Δ − {q} × Y − Y × {q})`. This characterizes the Abel map `t ↦ [t − q]`
by J. S. Milne, *Jacobian Varieties*, in *Arithmetic Geometry* (G. Cornell and J. H. Silverman,
eds.), Springer 1986, §2. The right side of `hα` unfolds `abelFamily Y q` for this choice of
section. Regularity of its local equations follows from `IsHypersurface.regular` since the
diagonal of a smooth curve is Cartier.

For positive genus take `M = O(−Θ)` by Milne, *loc. cit.*, §6, Remark 6.10(b), last formula.
The class `polarLine D M` is his `L′(−Θ)`. Lemma 6.8 computes its restriction up to inversion,
and additivity in the divisor gives the sign in the remark. The theta divisor comes from the
sum of `g − 1` copies of the pointed curve, so it is defined over the ground field. The equality
of classes can be checked over an algebraic closure since `Y × D` is proper and geometrically
integral. In genus zero `D` is a point, so `M = 0` works.

Here we construct a class with this property directly, in all genera. For a sufficiently
positive line `H` on `Y`, take the determinant of the direct image of `P` twisted by `H(q)`.
After translation by the Abel map, compare the section sequences for the moving point
and the fixed point `q`. Their quotient terms give `P` up to a line from `Y`, and restriction
at the identity determines this extra line. See `AbelRestriction.restrict_polar_of_acyclic`. -/
theorem exists_restrictLine_polarLine_of_diagonal {L : Type} [Field L] (Y : SchFT L)
    [Smooth Y.π] [IsProper Y.π] [GeometricallyConnected Y.π] (hd : ∀ z, Y.π.rdim z = 1)
    (q : star L ⟶ Y) {D : AGp (Sp L)} {P : Lines Y (PicCore.over D.alg)}
    (r : RepresentsZero Y q D P) (α : Y ⟶ D.alg)
    (F : (pullback Y.π Y.π).Line) (s : (pullback Y.π Y.π).Raw) (hs : F.Reg s)
    (hΔ : (pullback.diagonal Y.π).IsHypersurface s)
    (hα : specializeLine Y (PicCore.toOver α) P =
      normalize (T := PicCore.over Y) q
        (Scheme.pic (pullback Y.π (PicCore.over Y).hom) F -
          specializeLine Y (PicCore.toOver (Y.toBase ≫ q))
            (Scheme.pic (pullback Y.π (PicCore.over Y).hom) F))) :
    ∃ M : D.alg.X.Pic, restrictLine α (polarLine D M) = P := by
  have : ConnectedSpace (Y.π.fiber (IsLocalRing.closedPoint L)) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have : SmoothOfRelativeDimension 1 Y.π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, hd⟩
  have : IsProjective Y.π := PeriodRelations.Proper.Curve.projective Y.π q.hom q.over
  obtain ⟨D₀, P₀, _, hconn, r₀⟩ := PicCore.Picard.exists_rep Y q
  obtain ⟨e, -⟩ := r.exists_iso r₀
  have : GeometricallyConnected D.alg.π :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) (AGp.Cart.ofIso e).alg.pb hconn
  have : ConnectedSpace D.alg.X := GeometricallyConnected.connectedSpace_of_subsingleton D.alg.π
  let Q := (PicCore.slice Y q).hom.picMap (Scheme.pic _ F)
  obtain ⟨H, V, W, hV, hW, hv, hw⟩ := AbelRestriction.common_twist (Y := Y) (T := D.alg) P Q
  exact ⟨_, AbelRestriction.restrict_polar_of_acyclic hd q r α F s hs hΔ hα H V W hV hW hv hw⟩

end SectionConjecture.JacobianExistence
