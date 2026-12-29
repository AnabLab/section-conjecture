import SectionConjecture.Standard.LineBundleCross
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Global
import OAI.NumberTheory.Transcendence.Geo.Cx.Kunneth
import OAI.NumberTheory.Transcendence.Geo.QC.CohBC

/-!
# Künneth for a framed line on an affine first factor

This is the affine step of the Stacks Project, Lemma 33.29.1 (Tag 0BED), for #4692.
We extend the structure sheaf argument in openai/math, revision
`25d68c071b4859f800ddbe07a3d51f37830104d2`, file
`OAI/AlgebraicGeometry/FunctionFieldBSD/InfinitesimalLifting/Kun.lean`.
For line bundle coefficients we multiply the pullback of the right line by the
pulled back frame of the left line. Flat base change for this map computes
the external cup product in bidegree `(0, j)`.
-/

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped TensorProduct

namespace SectionConjecture.Standard.Rosati.LineCross

noncomputable section

variable {k : Type} [Field k] {X Y Z : Scheme.{0}}

/-- The Künneth property of the external product for the indicated scalar actions. -/
abbrev IsKunneth (f : X ⟶ Sp k) (g : Y ⟶ Sp k) (t : Z ⟶ Sp k)
    (p : Z ⟶ X) (q : Z ⟶ Y) (L : X.Line) (M : Y.Line) : Prop :=
  letI := L.toMod.scalar f.spSections
  letI := M.toMod.scalar g.spSections
  letI := (p.lineMap L * q.lineMap M).toMod.scalar t.spSections
  (cross p q L M).Kunneth k

variable {f : X ⟶ Sp k} {g : Y ⟶ Sp k} {t : Z ⟶ Sp k} {p : Z ⟶ X} {q : Z ⟶ Y}

/-- Express the target of the sheaf map using the scheme's pullback of lines. -/
private abbrev linePull (p : Z ⟶ X) (L : X.Line) :
    ModSh.Map p.map𝒪 L.toMod (p.lineMap L).toMod :=
  p.map𝒪.mapLine L

/-- Pull back along `q` and multiply by the pullback of the section along `p`. -/
private def mulPull (p : Z ⟶ X) (q : Z ⟶ Y) {L : X.Line} (M : Y.Line)
    (s : L.toMod.Sections) :
    ModSh.Map q.map𝒪 M.toMod (p.lineMap L * q.lineMap M).toMod :=
  (linePull q M).postcomp
    ((mul (p.lineMap L) (q.lineMap M)).applySections ((linePull p L).sections s))

/-- In degree zero on the left, the cup product is multiplication by a section.
The coefficient ring here is the full ring of functions on `X`. -/
private theorem cross_hZero (p : Z ⟶ X) (q : Z ⟶ Y) {L : X.Line} (M : Y.Line)
    (s : L.toMod.Sections) (x : X.𝒪.Sections) {j : ℤ} (y : M.toMod.H j) :
    letI := (p.lineMap L * q.lineMap M).toMod.scalar p.map𝒪.sections
    (cross p q L M).H (zero_add j) (L.toMod.hZero (x • s)) y =
      x • (mulPull p q M s).H j y := by
  let := (p.lineMap L).toMod.scalar p.map𝒪.sections
  let := (p.lineMap L * q.lineMap M).toMod.scalar p.map𝒪.sections
  unfold cross mulPull
  rw [Cx.Pairing.pre_H_apply, ModSh.Map.postcomp_H, AddMonoidHom.comp_apply]
  change (mul (p.lineMap L) (q.lineMap M)).cup (zero_add j)
    ((linePull p L).H 0 (L.toMod.hZero (x • s))) ((linePull q M).H j y) = _
  rw [ModSh.Map.H_hZero, map_smulₛₗ, ModSh.hZero_smul _ p.map𝒪.sections,
    ModSh.Pairing.cup_smul_left _ p.map𝒪.sections]
  apply congrArg (x • ·)
  exact (mul (p.lineMap L) (q.lineMap M)).cup_hZero_left _ _ (fun _ _ => rfl) _

/-- A frame identifies functions with the degree-zero classes of the line. -/
private theorem frame_hZero (f : X ⟶ Sp k) {L : X.Line} (s : L.toMod.Sections)
    (hs : ∀ x : X, IsUnit (M := X.𝒪 x) (s x ())) :
    letI := f.spSections.toAlgebra
    letI := L.toMod.scalar f.spSections
    ∃ a : X.𝒪.Sections ≃ₗ[k] L.toMod.H 0, ∀ x, a x = L.toMod.hZero (x • s) := by
  let := f.spSections.toAlgebra
  let := X.𝒪.self.scalar f.spSections
  let := L.toMod.scalar f.spSections
  let m := L.toMod.cupPair.applySections s
  have hm : ∀ x, Function.Bijective (m x) :=
    fun x => (IsUnit.isUnit_iff_mulRight_bijective (M := X.𝒪 x)).mp (hs x)
  let e := LinearEquiv.ofBijective (m.HLinear f.spSections 0) (m.bijective_H hm 0)
  let a : X.𝒪.Sections ≃ₗ[k] X.𝒪.self.H 0 := X.𝒪.self.hZeroLinear f.spSections
  exact ⟨a.trans e, fun x => m.H_hZero x⟩

/-- Multiplying the pullback by a frame preserves the base change property. -/
private theorem mulPull_isBC [IsAffine X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (pb : IsPullback p q f g) {L : X.Line} (M : Y.Line) (s : L.toMod.Sections)
    (hs : ∀ x : X, IsUnit (M := X.𝒪 x) (s x ())) (j : ℤ) :
    letI := M.toMod.scalar g.spSections
    letI := (p.lineMap L * q.lineMap M).toMod.scalar p.map𝒪.sections
    IsBC f.spSections ((mulPull p q M s).H j) := by
  have hmap : (mulPull p q M s).IsBC := by
    apply (q.map𝒪.isBC_mapLine M).postcomp
    intro z
    exact (IsUnit.isUnit_iff_mulLeft_bijective (M := Z.𝒪 z)).mp ((hs (p z)).map (p.map𝒪 z))
  have sq : IsPullback q (p ≫ X.toSpSections) g (Sp.map f.spSections) := by
    apply pb.flip.of_iso (.refl _) (.refl _) (asIso X.toSpSections) (.refl _)
    all_goals simp [Scheme.Hom.factor_toSpSections]
  let := f.spSections.toAlgebra
  have flat : f.spSections.Flat := (inferInstance : Module.Flat k X.𝒪.Sections)
  have bc := (QC.flatBC sq flat).module _ M.qc hmap j
  rw [Scheme.Hom.comp_spSections, Scheme.toSpSections_spSections, RingHom.comp_id] at bc
  exact bc

/-- A map out of a tensor product is bijective if after changing the first
factor it agrees on pure tensors with a base change isomorphism. -/
private theorem bijective_of_baseChange {A V W T : Type} [CommRing A] [Algebra k A]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup T] [Module k T] [Module A T] {b : W → T}
    (a : A ≃ₗ[k] V) (bc : IsBC (algebraMap k A) b) (F : V ⊗[k] W →ₗ[k] T)
    (h : ∀ x y, F (a x ⊗ₜ[k] y) = x • b y) : Function.Bijective F := by
  let d := TensorProduct.congr a (LinearEquiv.refl k W)
  have eq : ⇑F ∘ d = ⇑bc.equiv := by
    funext z
    change F (d z) = bc.equiv z
    induction z with
    | tmul x y =>
      simp only [d, TensorProduct.congr_tmul, LinearEquiv.refl_apply, bc.equiv_tmul, h]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  exact (Function.Bijective.of_comp_iff _ d.bijective).mp (eq.symm ▸ bc.equiv.bijective)

/-- Künneth for line bundles with a framed left factor on an affine scheme
(Stacks Project, Tag 0BED). The right factor need only be qcqs. -/
theorem affine_left [IsAffine X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    (pb : IsPullback p q f g) (w : p ≫ f = t) (L : X.Line) (M : Y.Line)
    (u : X.Rawˣ) (hu : L.Reg u.val) : IsKunneth f g t p q L M := by
  let := L.toMod.scalar f.spSections
  let := M.toMod.scalar g.spSections
  let := (p.lineMap L * q.lineMap M).toMod.scalar t.spSections
  have pair := cross_bilinear L M w (pb.w.symm.trans w)
  have van : ∀ i, i ≠ 0 → Subsingleton ((sections L).H i) :=
    fun _ hi => L.qc.acyclic.subsingleton hi
  refine (Cx.Pairing.kunneth_iff_concentrated_left pair van).2 ?_
  let s : L.toMod.Sections := L.toMod.sheets.mkGlobal u.val (LineBundle.toMod_global.mpr hu)
  have hs : ∀ x : X, IsUnit (M := X.𝒪 x) (s x ()) :=
    LineBundle.isUnit_apply (R := X.𝒪) u
  let := f.spSections.toAlgebra
  let := (p.lineMap L * q.lineMap M).toMod.scalar p.map𝒪.sections
  obtain ⟨a, ha⟩ := frame_hZero f s hs
  intro j n e
  have en : n = j := e.symm.trans (zero_add j)
  subst en
  refine bijective_of_baseChange a (mulPull_isBC pb M s hs n) _ ?_
  intro x y
  rw [Cx.Pairing.kunnethPiece_tmul, ha]
  exact cross_hZero p q M s x y

end

end SectionConjecture.Standard.Rosati.LineCross
