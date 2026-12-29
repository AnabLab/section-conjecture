import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.OCoh
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Basic
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC

/-!
# External products of line bundles on cochains

For #4692 we construct the pairing of the Stacks Project, Lemma 33.29.1
(Tag 0BED), on the derived sections complexes used by `ModSh.h`. Naturality
in the first argument holds for any commuting square of projections.

We extend the structure sheaf construction of openai/math, revision
`25d68c071b4859f800ddbe07a3d51f37830104d2`, in
`OAI/AlgebraicGeometry/FunctionFieldBSD/InfinitesimalLifting/{OCoh,Cup,Kun}.lean`,
using the framed line bundles of
`OAI/NumberTheory/Transcendence/Geo/Proj/{Line,LineScheme,LineBC}.lean`.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard.Rosati.LineCross

noncomputable section

variable {X X' X'' Y Z Z' : Scheme.{0}} {k : Type} [CommRing k]

/-- Derived global sections of a line bundle placed in degree zero. -/
abbrev sections (L : X.Line) := (L.toMod.ab.single 0).Rsections

/-- Pullback on cochains with the target line bundle specified by an equality. -/
def pull (i : X' ⟶ X) {L : X.Line} {L' : X'.Line} (e : i.lineMap L = L') :
    sections L ⟶ₖ sections L' :=
  ((i.map𝒪.mapLineOfEq e).arrow.single 0).rg

/-- Pullback over the base preserves the scalar action through global functions. -/
theorem pull_linear {i : X' ⟶ X} {L : X.Line} {L' : X'.Line}
    {f : X ⟶ Sp k} {t : X' ⟶ Sp k} (e : i.lineMap L = L') (h : i ≫ f = t) :
    letI := L.toMod.scalar f.spSections
    letI := L'.toMod.scalar t.spSections
    (pull i e).Linear k := by
  let := L.toMod.scalar f.spSections
  let := L'.toMod.scalar t.spSections
  have over : i.map𝒪.LiesOver (RingHom.id k) f.spSections t.spSections :=
    Scheme.Hom.liesOver_spSections (by simpa only [Sp.map_id, Category.comp_id] using h)
  exact (((i.map𝒪.mapLineOfEq e).semilinear_arrow over).single 0).rg

/-- Successive pullbacks agree with pullback along the composite on cochains. -/
theorem pull_comp {i : X' ⟶ X} {j : X'' ⟶ X'} {L : X.Line} {L' : X'.Line}
    {L'' : X''.Line} (ei : i.lineMap L = L') (ej : j.lineMap L' = L'')
    (ecomp : (j ≫ i).lineMap L = L'') :
    pull (j ≫ i) ecomp = (pull j ej).comp (pull i ei) := by
  have ha : ((j ≫ i).map𝒪.mapLineOfEq ecomp).arrow =
      (j.map𝒪.mapLineOfEq ej).arrow.comp (i.map𝒪.mapLineOfEq ei).arrow := by
    refine AbSh.Arrow.ext (TopSite.map_comp i.cts j.cts) fun x => ?_
    -- The bundle equalities only enter the regularity proofs.
    apply heq_of_eq
    exact AddMonoidHom.ext fun s => DFunLike.congr_fun (j.comp_mapOs i x) s
  unfold pull
  rw [ha, AbSh.Arrow.single_comp, CxSh.Arrow.rg_comp]

/-- Multiplication of germs in the local ring, with values in the product line. -/
def mul (L M : X.Line) : L.toMod.Pairing M.toMod (L * M).toMod where
  stalk x := LinearMap.mul (X.𝒪 x) (X.𝒪 x)
  good := by
    apply Sheets.map₂_of_regAt
    intro x s t hs ht
    exact LineBundle.RegAt.mul (L := L) (M := M) hs ht

/-- Pullback takes the cup product of two line bundle cochains to the cup
product of their pullbacks. -/
theorem pull_maps_mul {i : X' ⟶ X} {L M : X.Line} {L' M' : X'.Line}
    (eL : i.lineMap L = L') (eM : i.lineMap M = M')
    (e : i.lineMap (L * M) = L' * M') :
    (mul L M).rg.Maps (mul L' M').rg (pull i eL) (pull i eM) (pull i e) := by
  refine ((mul L M).mapsArrow_single (mul L' M') (i.map𝒪.mapLineOfEq eL)
    (i.map𝒪.mapLineOfEq eM) (i.map𝒪.mapLineOfEq e) ?_).rg
  exact fun x s t => (i.map𝒪 x).map_mul s t

/-- External product on cochains, obtained by pulling both inputs to `Z`
and multiplying in the indicated order. -/
def cross (p : Z ⟶ X) (q : Z ⟶ Y) (L : X.Line) (M : Y.Line) :
    Cx.Pairing (sections L) (sections M) (sections (p.lineMap L * q.lineMap M)) :=
  (mul (p.lineMap L) (q.lineMap M)).rg.pre (pull p rfl) (pull q rfl)

/-- The external product is bilinear for the scalar actions used by `ModSh.h`. -/
theorem cross_bilinear {f : X ⟶ Sp k} {g : Y ⟶ Sp k} {t : Z ⟶ Sp k}
    {p : Z ⟶ X} {q : Z ⟶ Y} (L : X.Line) (M : Y.Line) (hp : p ≫ f = t) (hq : q ≫ g = t) :
    letI := L.toMod.scalar f.spSections
    letI := M.toMod.scalar g.spSections
    letI := (p.lineMap L * q.lineMap M).toMod.scalar t.spSections
    (cross p q L M).Bilinear k := by
  let := L.toMod.scalar f.spSections
  let := M.toMod.scalar g.spSections
  let := (p.lineMap L).toMod.scalar t.spSections
  let := (q.lineMap M).toMod.scalar t.spSections
  let := (p.lineMap L * q.lineMap M).toMod.scalar t.spSections
  exact ((mul (p.lineMap L) (q.lineMap M)).bilinear_single t.spSections).rg.pre
    (pull_linear (L := L) rfl hp) (pull_linear (L := M) rfl hq)

-- Transport the composite and its bundle equality together.
private theorem pull_comp_of_eq {i : X' ⟶ X} {j : X'' ⟶ X'} {u : X'' ⟶ X}
    {L : X.Line} {L' : X'.Line} {L'' : X''.Line} (h : j ≫ i = u)
    (ei : i.lineMap L = L') (ej : j.lineMap L' = L'') (eu : u.lineMap L = L'') :
    (pull j ej).comp (pull i ei) = pull u eu := by
  subst u
  exact (pull_comp ei ej eu).symm

/-- Naturality of the external product on cochains when the first factor changes
and the second factor stays fixed. -/
theorem cross_maps_left {p : Z ⟶ X} {q : Z ⟶ Y} {p' : Z' ⟶ X'} {q' : Z' ⟶ Y}
    {i : X' ⟶ X} {j : Z' ⟶ Z} {L : X.Line} {L' : X'.Line} {M : Y.Line}
    (hp : j ≫ p = p' ≫ i) (hq : j ≫ q = q') (hi : i.lineMap L = L')
    (hj : j.lineMap (p.lineMap L * q.lineMap M) = p'.lineMap L' * q'.lineMap M) :
    (cross p q L M).Maps (cross p' q' L' M) (pull i hi) (.id _) (pull j hj) := by
  have hpi : (p' ≫ i).lineMap L = p'.lineMap L' := by
    rw [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply, hi]
  have ep : j.lineMap (p.lineMap L) = p'.lineMap L' := by
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hp, hpi]
  have eq : j.lineMap (q.lineMap M) = q'.lineMap M := by
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, hq]
  have left := (pull_comp_of_eq hp rfl ep hpi).trans (pull_comp hi rfl hpi)
  have right := pull_comp_of_eq hq rfl eq rfl
  intro a b c e x y
  unfold cross
  rw [Cx.Pairing.pre_f_apply, Cx.Pairing.pre_f_apply, pull_maps_mul ep eq hj]
  exact congrArg₂ (fun u v => (mul (p'.lineMap L') (q'.lineMap M)).rg.f e u v)
    (congrArg (fun F => F.f a x) left) (congrArg (fun F => F.f b y) right)

end

end SectionConjecture.Standard.Rosati.LineCross
