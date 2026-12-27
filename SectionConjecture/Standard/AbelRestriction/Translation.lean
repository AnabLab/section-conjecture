import SectionConjecture.Standard.AbelRestriction.Graph

/-!
# Translation by the Abel map

For a rigidified family representing the degree-zero Picard functor, translating by
the Abel image replaces the fixed point divisor by a graph. The additional twist
comes from the curve. Restricting to the zero parameter identifies the correction
in the polarization formula (Milne, *Jacobian Varieties*, Remark 6.10(b)).
-/

open AlgebraicGeometry CategoryTheory Limits
open OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore (star Lines specializeLine restrictLine
  normalize RepresentsZero toOver)

namespace SectionConjecture.JacobianExistence.AbelRestriction

attribute [local implicit_reducible] SFT.prod

noncomputable section

variable {k : Type} [Field k] {Y T U : SchFT k}
/-- The self-restriction of the graph line is pulled back from the diagonal. -/
lemma graph_specialize_self (t : T ⟶ Y) (F : Lines Y (PicCore.over Y)) :
    (graph t).picMap (specializeLine Y (toOver t) F) =
      t.hom.picMap ((pullback.diagonal Y.π).picMap F) := by
  rw [specializeLine, Scheme.Hom.picMap_picMap, Scheme.Hom.picMap_picMap,
    (graph_cart t).w]

/-- The value of a fixed line at a rational point has trivial Picard class. -/
lemma graph_base_constant (q : star k ⟶ Y) (H : Y.X.Pic) :
    (graph (T.toBase ≫ q)).picMap (constant (Y := Y) T H) = 0 := by
  rw [graph_constant, SFT.comp_hom, ← Scheme.Hom.picMap_picMap,
    show q.hom.picMap H = 0 from (Sp k).pic_subsingleton.elim _ _, map_zero]

/-- The moving section contributes the universal family and a fixed class on the curve. -/
lemma graph_eval_move (P : Lines Y (PicCore.over U)) (H : Y.X.Pic) (F : Lines Y (PicCore.over Y)) :
    let p := SFT.fst Y U
    let V := P + constant (Y := Y) U H
    (graph p).picMap (specializeLine Y (toOver (SFT.snd Y U)) V +
      specializeLine Y (toOver p) F) =
      P + constant (Y := Y) U (H + (pullback.diagonal Y.π).picMap F) := by
  intro p V
  dsimp only [V]
  rw [map_add, map_add, map_add, specialize_constant, graph_fst_specialize_snd,
    graph_constant, graph_specialize_self, add_assoc, map_add]
  rfl

/-- The fixed section contributes zero by rigidification at the marked point. -/
lemma graph_eval_fixed (q : star k ⟶ Y) (P : Lines Y (PicCore.over U)) (hb : PicCore.Based Y q P)
    (H Q : Y.X.Pic) :
    let V := P + constant (Y := Y) U H
    let T := Y.prod U
    (graph (T.toBase ≫ q)).picMap (specializeLine Y (toOver (SFT.snd Y U)) V +
      constant (Y := Y) T Q) = 0 := by
  intro V T
  dsimp only [V]
  rw [map_add, map_add, map_add, specialize_constant, graph_base_specialize q _ P hb,
    graph_base_constant, graph_base_constant, zero_add, zero_add]

variable {q : star k ⟶ Y} {D : AGp (Sp k)} {P : Lines Y (PicCore.over D.alg)}

/-- Add the Abel image of the first factor to the parameter in the second factor. -/
def translate (α : Y ⟶ D.alg) : Y.prod D.alg ⟶ D.alg :=
  SFT.prodMap α (𝟙 D.alg) ≫ D.addHom

/-- The universal family converts addition of parameters into addition of classes. -/
lemma specialize_add (r : RepresentsZero Y q D P) (t : T ⟶ D.alg.prod D.alg) :
    specializeLine Y (toOver (t ≫ D.addHom)) P =
      specializeLine Y (toOver (t ≫ SFT.fst D.alg D.alg)) P +
      specializeLine Y (toOver (t ≫ SFT.snd D.alg D.alg)) P := by
  have h := congrArg (specializeLine Y (toOver t)) r.add
  simp only [map_add, PicCore.specializeLine_specializeLine] at h
  exact h

/-- The family under translation by the Abel image of the curve. -/
lemma specialize_translate (r : RepresentsZero Y q D P) (α : Y ⟶ D.alg) :
    specializeLine Y (toOver (translate (D := D) α)) P =
      specializeLine Y (toOver (SFT.fst Y D.alg)) (specializeLine Y (toOver α) P) +
      specializeLine Y (toOver (SFT.snd Y D.alg)) P := by
  rw [translate, specialize_add r, SFT.prodMap_fst, SFT.prodMap_snd, Category.comp_id,
    PicCore.specializeLine_specializeLine]
  rfl

/-- Translation of the universal line by the Abel map replaces the fixed point divisor
by the moving graph. Rigidification contributes a twist from the first parameter. -/
lemma translate_family (r : RepresentsZero Y q D P) (α : Y ⟶ D.alg)
    (F : Lines Y (PicCore.over Y))
    (hα : specializeLine Y (toOver α) P =
      normalize q (F - specializeLine Y (toOver (Y.toBase ≫ q)) F))
    (H : Y.X.Pic) :
    let Q := (PicCore.slice Y q).hom.picMap F
    let V := P + constant (Y := Y) D.alg H
    let W := V + constant (Y := Y) D.alg Q
    let p := SFT.fst Y D.alg
    let e := SFT.snd Y D.alg
    ∃ R : Y.X.Pic, specializeLine Y (toOver (translate (D := D) α)) W =
      specializeLine Y (toOver e) V + specializeLine Y (toOver p) F +
        PicCore.twist Y (T := PicCore.over (Y.prod D.alg)) (p.hom.picMap R) := by
  intro Q V W p e
  refine ⟨-PicCore.atBase q (F - constant (Y := Y) Y Q), ?_⟩
  rw [specialize_constant_point] at hα
  dsimp only [W, V]
  rw [map_add, map_add, specialize_translate r α, hα, PicCore.normalize_apply,
    map_sub, map_sub, PicCore.specialize_twist, specialize_constant, specialize_constant,
    specialize_constant, map_add, specialize_constant, map_neg, map_neg]
  change ((specializeLine Y (toOver p) F - constant (Y := Y) (Y.prod D.alg) Q -
      PicCore.twist Y (T := PicCore.over (Y.prod D.alg))
        (p.hom.picMap (PicCore.atBase q (F - constant (Y := Y) Y Q))) +
      specializeLine Y (toOver e) P) + _) + _ = _
  abel

/-- The fibre of the universal line at the identity has class zero. -/
lemma specialize_zero (r : RepresentsZero Y q D P) :
    specializeLine Y (toOver D.zeroHom) P = 0 := by
  have h := map_zero (r.evaluate (PicCore.over (star k)))
  change specializeLine Y (PicCore.secOver D (PicCore.over (star k)) 0) P = 0 at h
  have e : PicCore.secOver D (PicCore.over (star k)) 0 = toOver D.zeroHom :=
    Over.OverMorphism.ext
      (PeriodRelations.ModularPeriods.Sec.zero_sec_hom.trans (Category.id_comp _))
  rwa [e] at h

/-- Restriction of the universal family along the zero section has class zero. -/
lemma slice_zero (r : RepresentsZero Y q D P) :
    (PicCore.slice Y D.zeroHom).hom.picMap P = 0 := by
  let j := (PicCore.slice Y (𝟙 (star k))).hom
  have e : (PicCore.slice Y D.zeroHom).hom = j ≫ PicCore.changeParam Y (toOver D.zeroHom) := by
    apply pullback.hom_ext
    · rw [Category.assoc, change_fst]
      exact (SFT.pair_fst_hom (𝟙 Y) (Y.toBase ≫ D.zeroHom)).trans
        (SFT.pair_fst_hom (𝟙 Y) (Y.toBase ≫ 𝟙 (star k))).symm
    · rw [Category.assoc, change_snd, ← Category.assoc]
      change (SFT.pair (𝟙 Y) (Y.toBase ≫ D.zeroHom)).hom ≫ (SFT.snd Y D.alg).hom =
        ((SFT.pair (𝟙 Y) (Y.toBase ≫ 𝟙 (star k))).hom ≫ (SFT.snd Y (star k)).hom) ≫ D.zeroHom.hom
      simp only [SFT.pair_snd_hom, Category.comp_id, SFT.comp_hom]
  rw [e, ← Scheme.Hom.picMap_picMap]
  change j.picMap (specializeLine Y (toOver D.zeroHom) P) = 0
  rw [specialize_zero r, map_zero]

/-- Translation of zero by the Abel map recovers the Abel map. -/
lemma slice_translate (r : RepresentsZero Y q D P) (α : Y ⟶ D.alg) :
    PicCore.slice Y D.zeroHom ≫ translate (D := D) α = α := by
  have h : specializeLine Y (toOver (PicCore.slice Y D.zeroHom ≫ translate (D := D) α)) P =
      specializeLine Y (toOver α) P := by
    rw [translate, ← Category.assoc, specialize_add r]
    simp only [Category.assoc, SFT.prodMap_fst, SFT.prodMap_snd, Category.comp_id,
      PicCore.slice, SFT.pair_fst_assoc, SFT.pair_snd, Category.id_comp]
    have hz : specializeLine Y (toOver (Y.toBase ≫ D.zeroHom)) P = 0 := by
      change specializeLine Y (toOver Y.toBase ≫ toOver D.zeroHom) P = 0
      rw [← PicCore.specializeLine_specializeLine, specialize_zero r, map_zero]
    rw [hz, add_zero]
  exact SFT.Hom.ext (congrArg Over.Hom.left
    ((r.universal _ (PicCore.Neutral.specialize r.neutral (toOver α))
      (r.based.specialize (toOver α))).unique h rfl))

/-- The extra line pulled back from `Y` is determined by the zero section. This removes
the choice of high twist in the construction of the determinant. -/
lemma polar_of_translate (r : RepresentsZero Y q D P) (α : Y ⟶ D.alg)
    (M : D.alg.X.Pic) (K : Y.X.Pic)
    (h : (translate (D := D) α).hom.picMap M - (SFT.snd Y D.alg).hom.picMap M =
      P + constant (Y := Y) D.alg K) :
    restrictLine α (polarLine D M) = P := by
  let z := PicCore.slice Y D.zeroHom
  have hz : z.hom ≫ (SFT.snd Y D.alg).hom = Y.π ≫ D.zeroHom.hom :=
    (SFT.pair_snd_hom (𝟙 Y) (Y.toBase ≫ D.zeroHom)).trans (SFT.comp_hom ..)
  have hz₁ : z.hom ≫ pullback.fst Y.π D.alg.π = 𝟙 _ :=
    (SFT.pair_fst_hom (𝟙 Y) (Y.toBase ≫ D.zeroHom)).trans SFT.id_hom
  have hK : α.hom.picMap M = K := by
    have e := congrArg z.hom.picMap h
    have h₀ : D.zeroHom.hom.picMap M = 0 := (Sp k).pic_subsingleton.elim _ _
    rw [map_sub, map_add, Scheme.Hom.picMap_picMap, ← SFT.comp_hom, slice_translate r,
      Scheme.Hom.picMap_picMap, hz, ← Scheme.Hom.picMap_picMap, h₀, map_zero, sub_zero,
      slice_zero r, zero_add, constant, Scheme.Hom.picMap_picMap, hz₁, Scheme.Hom.id_picMap] at e
    exact e
  let t := SFT.prodMap α (𝟙 D.alg)
  have ht : t.hom = PicCore.restrictObj α (PicCore.over D.alg) := by
    apply pullback.hom_ext
    · exact (SFT.prodMap_fst_hom α (𝟙 D.alg)).trans
        (PicCore.restrictObj_fst α (PicCore.over D.alg)).symm
    · have h' := SFT.prodMap_snd_hom α (𝟙 D.alg)
      rw [SFT.id_hom, Category.comp_id] at h'
      exact h'.trans (PicCore.restrictObj_snd α (PicCore.over D.alg)).symm
  have ht₁ : t.hom ≫ pullback.fst D.alg.π D.alg.π =
      pullback.fst Y.π D.alg.π ≫ α.hom := SFT.prodMap_fst_hom ..
  have ht₂ : t.hom ≫ pullback.snd D.alg.π D.alg.π = (SFT.snd Y D.alg).hom := by
    have h' := SFT.prodMap_snd_hom α (𝟙 D.alg)
    rw [SFT.id_hom, Category.comp_id] at h'
    exact h'
  rw [restrictLine, polarLine, ← ht, map_sub, map_sub, Scheme.Hom.picMap_picMap,
    Scheme.Hom.picMap_picMap, Scheme.Hom.picMap_picMap, ht₁, ht₂, sub_right_comm,
    ← Scheme.Hom.picMap_picMap (pullback.fst Y.π D.alg.π) α.hom, hK]
  exact sub_eq_iff_eq_add.mpr h

end

end SectionConjecture.JacobianExistence.AbelRestriction
