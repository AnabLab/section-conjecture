import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Rep
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Instance
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Representation
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.Curve.Marking
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Representing objects of `Pic⁰` of a curve over a field are proper

`RelPic.isProper_and_geometricallyConnected_of_representsZero`: every representing object of the
rigidified `Pic⁰` of a pointed smooth proper geometrically connected curve over a field
(`PicCore.RepresentsZero`) is proper with geometrically connected fibres, since it is isomorphic
to the one of openai/math's `PicCore.Picard.exists_rep`.

The instance `PicCore.picard` needs `Resolution.Available`, from
`OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Instance`. That module imports
`Mathlib.Tactic.Ring.NamePowerVars` (through `OAI.AlgebraicGeometry.Resolution.Supported` and
`Mathlib.RingTheory.PowerSeries.Substitution`), whose syntax `name_power_vars … over …` makes
`over` a keyword in every file that imports it: write `«over»` for `RelPic.over` there.
-/

noncomputable section

namespace SectionConjecture.RelPic

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD

/-- Let `X` be a smooth proper curve over a field `k`, geometrically connected, with a rational
point `x`. Every commutative group scheme `D` that represents the `Pic⁰` of `X` rigidified along
`x` (`PicCore.RepresentsZero`) is proper over `k` with geometrically connected fibres.

Proof: from `PicCore.Picard.exists_rep`, which gives a projective representing object with
geometrically connected fibres, and `PicCore.RepresentsZero.exists_iso`. -/
theorem isProper_and_geometricallyConnected_of_representsZero {k : Type} [Field k]
    {X : SchFT k} [Smooth X.π] [IsProper X.π] [GeometricallyConnected X.π]
    (hd : ∀ z, X.π.rdim z = 1) {x : PicCore.star k ⟶ X} {D : AGp (Sp k)}
    {P : PicCore.Lines X (PicCore.over D.alg)} (r : PicCore.RepresentsZero X x D P) :
    IsProper D.alg.π ∧ GeometricallyConnected D.alg.π := by
  have : ConnectedSpace (X.π.fiber (IsLocalRing.closedPoint k)) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback _ _)
  have : SmoothOfRelativeDimension 1 X.π :=
    Scheme.Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨inferInstance, hd⟩
  have : IsProjective X.π := PeriodRelations.Proper.Curve.projective X.π x.hom x.over
  obtain ⟨D₀, P₀, hproj, hconn, r₀⟩ := PicCore.Picard.exists_rep X x
  obtain ⟨e, -⟩ := r.exists_iso r₀
  exact ⟨MorphismProperty.of_isPullback (P := @IsProper) (AGp.Cart.ofIso e).alg.pb
      hproj.isProper,
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) (AGp.Cart.ofIso e).alg.pb
      hconn⟩

end SectionConjecture.RelPic
