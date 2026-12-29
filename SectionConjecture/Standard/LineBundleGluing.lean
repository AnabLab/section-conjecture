import SectionConjecture.Standard.LineBundleAffine
import SectionConjecture.Standard.LineBundleExcision
import OAI.NumberTheory.Transcendence.Geo.Betti.Kunneth
import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC

/-!
# Gluing the Künneth pairing for line bundles

For #4692 (Stacks Project, Lemma 33.29.1, Tag 0BED) we extend the structure
sheaf approach of openai/math, revision `25d68c071b4859f800ddbe07a3d51f37830104d2`,
in `OAI/AlgebraicGeometry/FunctionFieldBSD/InfinitesimalLifting/Kun.lean`.
We use excision for the restricted lines on the first factor and their external
products on the pullback. The affine calculation needs a frame, so we glue over
a finite cover by framed affines, using ordinary Mayer–Vietoris induction on
the compact overlaps inside each new chart.
-/

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard.Rosati.LineCross

variable {k : Type} [Field k] {X Y Z : Scheme.{0}}

/-- Mayer–Vietoris induction starting from affine opens equipped with a frame of `L`. -/
private theorem induction_frame [CompactSpace X] [QuasiSeparatedSpace X]
    (L : X.Line) (P : X.Opens → Prop)
    (aff : ∀ U : X.Opens, IsAffineOpen U → ∀ u : X.Rawˣ, L.RegOn U u.val → P U)
    (glue : ∀ U V : X.Opens, P U → P V → P (U ⊓ V) → P (U ⊔ V)) : P ⊤ := by
  classical
  have framed (V : X.Opens) (hc : IsCompact (V : Set X)) (u : X.Rawˣ)
      (hu : L.RegOn V u.val) : P V :=
    QC.mv_binary P hc (.of_quasiSeparatedSpace _)
      (fun W hW ha => aff W ha u (hu.mono hW)) glue
  have localFrame (x : X) :
      ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ ∃ u : X.Rawˣ, L.RegOn U u.val := by
    obtain ⟨u, hu⟩ := L.exists_frame' x
    obtain ⟨V, hx, hV⟩ := hu.exists_regOn
    obtain ⟨U, ha, hU, hUV⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := V) hx
    exact ⟨U, hU, ha, u, hV.mono hUV⟩
  choose U hx ha u hu using localFrame
  have finiteUnion (s : Finset X) : IsCompact ((s.sup U : X.Opens) : Set X) ∧ P (s.sup U) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact ⟨isCompact_empty, aff _ (isAffineOpen_bot X) 1 (fun _ h => h.elim)⟩
    | @insert x s _ ih =>
      rw [Finset.sup_insert]
      have hc := (ha x).isCompact
      refine ⟨hc.union ih.1, glue _ _ (aff _ (ha x) (u x) (hu x)) ih.2 ?_⟩
      exact framed _ (hc.inter_of_isOpen ih.1 (U x).isOpen (s.sup U).isOpen)
        (u x) ((hu x).mono inf_le_left)
  have htop : IsCompactElement (⊤ : X.Opens) :=
    (TopologicalSpace.Opens.isCompactElement_iff _).mpr isCompact_univ
  obtain ⟨s, hs⟩ := (isCompactElement_iff_exists_le_iSup_of_le_iSup _).mp htop X U
    (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩)
  rw [← top_le_iff.mp hs]
  exact (finiteUnion s).2

private theorem restrict_line (L : X.Line) {U V : X.Opens} (h : U ≤ V) :
    (X.homOfLE h).lineMap (V.ι.lineMap L) = U.ι.lineMap L := by
  rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, Scheme.homOfLE_ι]

/-- The external product on the inverse image of an open of the first factor. -/
private noncomputable abbrev productOn (p : Z ⟶ X) (q : Z ⟶ Y)
    (L : X.Line) (M : Y.Line) (U : X.Opens) :=
  (p ∣_ U).lineMap (U.ι.lineMap L) * ((p ⁻¹ᵁ U).ι ≫ q).lineMap M

private theorem productOn_eq (p : Z ⟶ X) (q : Z ⟶ Y) (L : X.Line) (M : Y.Line) (U : X.Opens) :
    (p ⁻¹ᵁ U).ι.lineMap (p.lineMap L * q.lineMap M) = productOn p q L M U := by
  unfold productOn
  rw [map_mul, ← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, ← morphismRestrict_ι]
  simp only [Scheme.Hom.comp_lineMap, MonoidHom.comp_apply]

private theorem restrict_product (p : Z ⟶ X) (q : Z ⟶ Y) (L : X.Line) (M : Y.Line)
    {U V : X.Opens} (h : U ≤ V) :
    (Z.homOfLE (p.preimage_mono h)).lineMap (productOn p q L M V) = productOn p q L M U := by
  rw [← productOn_eq, ← productOn_eq, restrict_line]

private theorem maps_restrict (p : Z ⟶ X) (q : Z ⟶ Y) (L : X.Line) (M : Y.Line)
    {U V : X.Opens} (h : U ≤ V) :
    (cross (p ∣_ V) ((p ⁻¹ᵁ V).ι ≫ q) (V.ι.lineMap L) M).Maps
      (cross (p ∣_ U) ((p ⁻¹ᵁ U).ι ≫ q) (U.ι.lineMap L) M)
      (pull _ (restrict_line L h)) (.id _) (pull _ (restrict_product p q L M h)) :=
  cross_maps_left (morphismRestrict_homOfLE p U V h).symm
    (Z.homOfLE_ι_assoc _ q) (restrict_line L h) (restrict_product p q L M h)

private theorem linear_restrict (f : X ⟶ Sp k) {U V : X.Opens} {h : U ≤ V}
    {A : V.toScheme.Line} {B : U.toScheme.Line} (e : (X.homOfLE h).lineMap A = B) :
    letI := A.toMod.scalar (V.ι ≫ f).spSections
    letI := B.toMod.scalar (U.ι ≫ f).spSections
    (pull _ e).Linear k :=
  pull_linear e (X.homOfLE_ι_assoc h f)

private abbrev On (f : X ⟶ Sp k) (g : Y ⟶ Sp k) (t : Z ⟶ Sp k)
    (p : Z ⟶ X) (q : Z ⟶ Y) (L : X.Line) (M : Y.Line) (U : X.Opens) : Prop :=
  IsKunneth (U.ι ≫ f) g ((p ⁻¹ᵁ U).ι ≫ t) (p ∣_ U) ((p ⁻¹ᵁ U).ι ≫ q) (U.ι.lineMap L) M

variable {f : X ⟶ Sp k} {g : Y ⟶ Sp k} {t : Z ⟶ Sp k} {p : Z ⟶ X} {q : Z ⟶ Y}

private theorem restrict_over (w : p ≫ f = t) (U : X.Opens) :
    (p ∣_ U) ≫ U.ι ≫ f = (p ⁻¹ᵁ U).ι ≫ t := by
  rw [morphismRestrict_ι_assoc, w]

/-- Excision on both schemes compares the four external products for a binary cover. -/
private theorem on_sup (pb : IsPullback p q f g) (w : p ≫ f = t) (L : X.Line) (M : Y.Line)
    (U V : X.Opens) (hu : On f g t p q L M U) (hv : On f g t p q L M V)
    (hi : On f g t p q L M (U ⊓ V)) : On f g t p q L M (U ⊔ V) :=
  letI := ((U ⊔ V).ι.lineMap L).toMod.scalar ((U ⊔ V).ι ≫ f).spSections
  letI := (U.ι.lineMap L).toMod.scalar (U.ι ≫ f).spSections
  letI := (V.ι.lineMap L).toMod.scalar (V.ι ≫ f).spSections
  letI := ((U ⊓ V).ι.lineMap L).toMod.scalar ((U ⊓ V).ι ≫ f).spSections
  letI := M.toMod.scalar g.spSections
  letI := (productOn p q L M (U ⊔ V)).toMod.scalar ((p ⁻¹ᵁ (U ⊔ V)).ι ≫ t).spSections
  letI := (productOn p q L M U).toMod.scalar ((p ⁻¹ᵁ U).ι ≫ t).spSections
  letI := (productOn p q L M V).toMod.scalar ((p ⁻¹ᵁ V).ι ≫ t).spSections
  letI := (productOn p q L M (U ⊓ V)).toMod.scalar ((p ⁻¹ᵁ (U ⊓ V)).ι ≫ t).spSections
  let a : U ≤ U ⊔ V := le_sup_left
  let b : V ≤ U ⊔ V := le_sup_right
  let c : U ⊓ V ≤ U := inf_le_left
  let d : U ⊓ V ≤ V := inf_le_right
  let leftCart := cart_sup U V (restrict_line L a) (restrict_line L b)
    (restrict_line L c) (restrict_line L d)
  let productCart := cart_sup (p ⁻¹ᵁ U) (p ⁻¹ᵁ V)
    (restrict_product p q L M a) (restrict_product p q L M b)
    (restrict_product p q L M c) (restrict_product p q L M d)
  let qOver : ((p ⁻¹ᵁ (U ⊔ V)).ι ≫ q) ≫ g = (p ⁻¹ᵁ (U ⊔ V)).ι ≫ t := by
    rw [Category.assoc, ← pb.w, w]
  -- Specify the preimages of the union and intersection to match the scalar actions above.
  leftCart.kunnethLeft (A' := sections (productOn p q L M (U ⊔ V)))
    (D' := sections (productOn p q L M (U ⊓ V))) productCart (fun _ => inferInstance)
    (cross_bilinear ((U ⊔ V).ι.lineMap L) M (restrict_over w _) qOver) hu hv hi
    (maps_restrict p q L M a) (maps_restrict p q L M b)
    (maps_restrict p q L M c) (maps_restrict p q L M d)
    (linear_restrict f (restrict_line L a)) (linear_restrict f (restrict_line L b))
    (linear_restrict f (restrict_line L c)) (linear_restrict f (restrict_line L d))
    (linear_restrict t (restrict_product p q L M a))
    (linear_restrict t (restrict_product p q L M d))

/-- Restriction to the top open compares the pairings by quasi-isomorphisms. -/
private theorem of_on_top (pb : IsPullback p q f g) (w : p ≫ f = t) (L : X.Line) (M : Y.Line)
    (h : On f g t p q L M ⊤) : IsKunneth f g t p q L M :=
  let U : X.Opens := ⊤
  letI := L.toMod.scalar f.spSections
  letI := M.toMod.scalar g.spSections
  letI := (p.lineMap L * q.lineMap M).toMod.scalar t.spSections
  letI := (U.ι.lineMap L).toMod.scalar (U.ι ≫ f).spSections
  letI := (productOn p q L M U).toMod.scalar ((p ⁻¹ᵁ U).ι ≫ t).spSections
  letI : IsIso U.ι := inferInstanceAs (IsIso X.topIso.hom)
  letI : IsIso (p ⁻¹ᵁ U).ι := inferInstanceAs (IsIso Z.topIso.hom)
  let e := productOn_eq p q L M U
  let m := cross_maps_left (L := L) (M := M) (q := q)
    (morphismRestrict_ι p U).symm rfl rfl e
  (m.kunneth_iff (cross_bilinear L M w (pb.w.symm.trans w)) h.bilinear
    (pull_linear (i := U.ι) (L := L) (f := f) rfl rfl) Cx.Hom.linear_id
    (pull_qiso rfl) Cx.Hom.qiso_id (pull_qiso e)).mpr h

/-- Künneth for the external product of two line bundles on qcqs schemes over a field
(Stacks Project, Tag 0BED). This supplies the pairing for #4692, used for Rosati positivity
in §2, `lemma:real-calculus`, of *The Abelian Zilber–Pink Conjecture*. -/
theorem qcqs [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    {f : X ⟶ Sp k} {g : Y ⟶ Sp k} {t : Z ⟶ Sp k} {p : Z ⟶ X} {q : Z ⟶ Y}
    (pb : IsPullback p q f g) (w : p ≫ f = t) (L : X.Line) (M : Y.Line) :
    IsKunneth f g t p q L M := by
  apply of_on_top pb w
  refine induction_frame L (On f g t p q L M) ?_ (on_sup pb w L M)
  intro U ha u hu
  have : IsAffine U := ha
  exact affine_left ((isPullback_morphismRestrict p U).paste_vert pb) (restrict_over w U)
    (U.ι.lineMap L) M (Units.map U.ι.rawMap.toMonoidHom u) hu.pull_ι

end SectionConjecture.Standard.Rosati.LineCross
