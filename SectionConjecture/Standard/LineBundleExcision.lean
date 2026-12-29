import SectionConjecture.Standard.LineBundleCross
import OAI.NumberTheory.Transcendence.Geo.Topos.ProductShape

/-!
# Excision for line bundle cochains

For #4692 (Stacks Project, Lemma 33.29.1, Tag 0BED), we extend the
structure sheaf argument of openai/math in
`OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Kun`, revision
`25d68c071b4859f800ddbe07a3d51f37830104d2`, to arbitrary compatible lines.
Specifying the four lines separately lets the same square apply to external
products after base change. On each stalk the pullback still acts by the
local ring map, so an open immersion identifies the Godement data.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard.Rosati.LineCross

variable {X X' X'' : Scheme.{0}}

private theorem dataMap_bijective {i : X' ⟶ X} [IsOpenImmersion i]
    {L : X.Line} {L' : X'.Line} (e : i.lineMap L = L') :
    ∀ x n, Function.Bijective (((i.map𝒪.mapLineOfEq e).arrow.single 0).dataMap x n) := by
  let := TopSite.LocalSlice.assemblyStep.{0,0}
  refine TopSite.LocalSlice.dataMap _ i.isOpenEmbedding.isLocalHomeomorph ?_
  intro x n
  have hx : Function.Bijective ((i.map𝒪.mapLineOfEq e).arrow.app x) := i.bijective_mapOs x
  exact ⟨Cx.single.map_f_injective 0 n _ hx.1, Cx.single.map_f_surjective 0 n _ hx.2⟩

/-- Pullback along a scheme isomorphism is a quasi-isomorphism on line bundle cochains. -/
theorem pull_qiso {i : X' ⟶ X} [IsIso i] {L : X.Line} {L' : X'.Line}
    (e : i.lineMap L = L') : (pull i e).Qiso := by
  have h := fun x => CxSh.Arrow.match_rg x (dataMap_bijective e x)
  exact Cx.Hom.qiso_of_bijective _ fun n =>
    ⟨Cx.ProductShape.injective h i.homeomorph.surjective n,
      Cx.ProductShape.surjective h i.homeomorph.injective n⟩

-- Excision needs commutativity before taking derived sections.
private theorem single_comp_of_eq {i : X' ⟶ X} {a : X'' ⟶ X'} {c : X'' ⟶ X}
    {L : X.Line} {A : X'.Line} {D : X''.Line}
    (hi : i.lineMap L = A) (ha : a.lineMap A = D) (h : a ≫ i = c) (hc : c.lineMap L = D) :
    ((a.map𝒪.mapLineOfEq ha).arrow.single 0).comp ((i.map𝒪.mapLineOfEq hi).arrow.single 0) =
      (c.map𝒪.mapLineOfEq hc).arrow.single 0 := by
  subst c
  rw [← AbSh.Arrow.single_comp]
  apply congrArg (AbSh.Arrow.single 0)
  symm
  refine AbSh.Arrow.ext (TopSite.map_comp i.cts a.cts) fun x => ?_
  exact heq_of_eq (AddMonoidHom.ext fun s => DFunLike.congr_fun (a.comp_mapOs i x) s)

private theorem excises_sup (U V : X.Opens) :
    Excises (X.homOfLE (inf_le_left (a := U) (b := V)))
      (X.homOfLE (inf_le_right (a := U) (b := V)))
      (X.homOfLE (le_sup_left (a := U) (b := V)))
      (X.homOfLE (le_sup_right (a := U) (b := V))) where
  comm := by
    rintro ⟨x, hx⟩
    simp only [Scheme.homOfLE_apply']
    exact Subtype.ext rfl
  mono := (X.homOfLE _).isOpenEmbedding.injective
  mono' := (X.homOfLE _).isOpenEmbedding.injective
  pull := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    rw [Scheme.homOfLE_apply', Scheme.homOfLE_apply'] at h
    obtain rfl : x = y := congrArg Subtype.val h
    exact ⟨⟨x, hx, hy⟩, X.homOfLE_apply' .., X.homOfLE_apply' ..⟩
  lifts := by
    rintro ⟨x, hx⟩ h
    have hv : x ∈ V := (show x ∈ U ∨ x ∈ V from hx).resolve_left fun hu =>
      h ⟨⟨x, hu⟩, X.homOfLE_apply' ..⟩
    refine ⟨⟨x, hv⟩, X.homOfLE_apply' .., ?_⟩
    rintro ⟨y, hy⟩ he
    rw [Scheme.homOfLE_apply'] at he
    have hyx : y = x := congrArg Subtype.val he
    exact Subtype.ext hyx

/-- The Mayer–Vietoris square for separately specified compatible lines on a binary
union, its two opens and their intersection (Stacks Project, Tag 0BED). -/
theorem cart_sup (U V : X.Opens) {L : (U ⊔ V).toScheme.Line}
    {A : U.toScheme.Line} {B : V.toScheme.Line} {D : (U ⊓ V).toScheme.Line}
    (hi : (X.homOfLE (le_sup_left (a := U) (b := V))).lineMap L = A)
    (hj : (X.homOfLE (le_sup_right (a := U) (b := V))).lineMap L = B)
    (ha : (X.homOfLE (inf_le_left (a := U) (b := V))).lineMap A = D)
    (hb : (X.homOfLE (inf_le_right (a := U) (b := V))).lineMap B = D) :
    Cx.IsCart (pull _ hi) (pull _ hj) (pull _ ha) (pull _ hb) := by
  let c := X.homOfLE (show U ⊓ V ≤ U ⊔ V from inf_le_left.trans le_sup_left)
  have hc : c.lineMap L = D := by
    rw [← ha, ← hi, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, X.homOfLE_homOfLE]
  have sq := (single_comp_of_eq hi ha (X.homOfLE_homOfLE _ _) hc).trans
    (single_comp_of_eq hj hb (X.homOfLE_homOfLE _ _) hc).symm
  exact .of_shortExact (CxSh.Arrow.shortExact_rg sq (excises_sup U V)
    (dataMap_bijective hi) (fun y _ => dataMap_bijective hj y) (dataMap_bijective hb))

end SectionConjecture.Standard.Rosati.LineCross
