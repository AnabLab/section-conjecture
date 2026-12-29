import SectionConjecture.LogBound.AbelianPanel.Paths
import SectionConjecture.LogBound.PlaneAnchor.ContractAttachment

/-!
# The two attachment rows of the contracted cone

C2.16a, #2721 and doubt 6 of #3672. The incidence row is curve minus line,
and the reduced row is Q minus P. The surviving Q coordinate subtracts the
line boundary. Thus the positive graph class on the path Q to P is −δ(1).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell SFT Betti
open SectionConjecture.LogBound.AbelianPanel.TwoMarks

/-- Two cone maps with the same first component differ by a descent through the cone. -/
private lemma coneMap_sub_desc {S : Scheme.{0}} {A B A' B' : Cell (SFT S)} (f : A ⟶ B)
    (f' : A' ⟶ B') (a : A ⟶ A') (b₁ b₂ g : B ⟶ B') (h₁ : a ≫ f' = f ≫ b₁)
    (h₂ : a ≫ f' = f ≫ b₂) (hz : f ≫ g = 0) (hb : b₁ = b₂ + g) :
    coneMap f f' a b₁ h₁ - coneMap f f' a b₂ h₂ = coneDesc f g hz ≫ inCone f' := by
  subst hb
  ext (i|i) (j|j) <;> simp [comp_f]

/-- Restrict a marked relative lift to the two components. The class on
the line is a boundary. Its coefficient corrects the class on the curve,
with one minus sign. No basis or period is assumed. -/
theorem joining_cone_of_contraction {S : Scheme.{0}} {C J Z : SFT S}
    (x : Option Unit → (SFT.base S ⟶ C)) (y : Option Unit → (SFT.base S ⟶ J))
    (z : Option Unit → (SFT.base S ⟶ Z))
    (c : C ⟶ Z) (l : J ⟶ Z) (hc : ∀ i, x i ≫ c = z (id i))
    (hl : ∀ i, y i ≫ l = z (id i)) (s : S.pt ℂ) (R : Type) [CommRing R]
    (a : (cell x).HB s R 1) (d : (Z.markCell z).HB s R 1) :
    let T := single (SFT.base S)
    let row := fun i => Cell.plus.lift (singleMap (x i)) (-singleMap (y i))
    let f := Cell.plus.desc (row (some ())) (row none)
    let b := Cell.plus.desc (𝟙 (single C)) (singleMap J.toBase ≫ singleMap (x none))
    let π := Cell.plus.desc (singleMap c) (singleMap l)
    ∀ (sq : Cell.plus.fst T T ≫ diff x = f ≫ b) (zero : f ≫ π = 0),
      let u := coneMap f (diff x) (Cell.plus.fst T T) b sq
      Function.Injective (pullB s R 1 u) →
      pullB s R 1 u a =
        pullB s R 1 (coneDesc f π zero ≫ inCone (singleMap (markMap z))) d →
      ∃ t : R,
        pullB s R 1 (toMarks y ≫ markCellMap l id hl) d =
          δB s R (diff y) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R t) ∧
        a = pullB s R 1 (toMarks x ≫ markCellMap c id hc) d -
          δB s R (diff x) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R t) := by
  intro T row f b π sq zero u hu hrel
  have comp {X Y W : Cell (SFT S)} {g₁ : X ⟶ Y} {g₂ : Y ⟶ W} {g₃ : X ⟶ W} (h : g₁ ≫ g₂ = g₃)
      (i : ℤ) (e : W.HB s R i) := ContractAttachment.pullB_comp s R h i e
  -- Any endomorphism of the base over itself is the identity.
  have hbase (v : SFT.base S ⟶ J) : v ≫ J.toBase = 𝟙 _ :=
    (SFT.hom_base _).trans (SFT.hom_base _).symm
  -- At the closing component the contraction factors through the base.
  have hz : pullB s R 1 (inCone (diff y))
      (pullB s R 1 (toMarks y ≫ markCellMap l id hl) d) = 0 := by
    have : Nonempty ((SFT.base S).pt s) := ⟨SFT.basePt _⟩
    have : Subsingleton (Betti.cohom R ((SFT.base S).pt s) 1) :=
      Betti.cohom_subsingleton_contractible (by decide)
    have hb := (singleB s R 1 (SFT.base S)).injective.subsingleton
    have e : inCone (diff y) ≫ toMarks y ≫ markCellMap l id hl =
        Cell.plus.inr (single C) (single J) ≫ inCone f ≫ coneDesc f π zero ≫
          inCone (singleMap (markMap z)) := by
      rw [toMarks_inCone_assoc, markCellMap, Cell.pairMap, inCone_coneMap, inCone_desc_assoc,
        show π = Cell.plus.desc (singleMap c) (singleMap l) from rfl,
        Cell.plus.inr_desc_assoc]
    rw [← pullS_comp_apply, e, pullS_comp_apply, pullS_comp_apply, ← hrel,
      ← pullS_comp_apply, ← pullS_comp_apply, Category.assoc,
      show u = coneMap f (diff x) (Cell.plus.fst T T) b sq from rfl,
      inCone_coneMap, ← Category.assoc,
      show b = Cell.plus.desc (𝟙 (single C)) (singleMap J.toBase ≫ singleMap (x none)) from rfl,
      Cell.plus.inr_desc, Category.assoc, pullS_comp_apply]
    rw [hb.elim (pullB s R 1 (singleMap (x none) ≫ inCone (diff x)) a) 0, map_zero]
  obtain ⟨k, hk⟩ := (Cell.exact_δS_pullS (SFT.anFunctor s) R (diff y) (zero_add 1)
    (pullB s R 1 (toMarks y ≫ markCellMap l id hl) d)).mp hz
  have hk' : δB s R (diff y) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R ((unitB s R).symm k)) =
      pullB s R 1 (toMarks y ≫ markCellMap l id hl) d := by
    rw [LinearEquiv.apply_symm_apply]
    exact hk
  refine ⟨(unitB s R).symm k, hk'.symm, ?_⟩
  -- The map to the line pair: zero on the curve and `−id + J.toBase ≫ y none` on the line.
  let b' : (single C).plus (single J) ⟶ single J :=
    Cell.plus.desc 0 (-𝟙 _ + singleMap J.toBase ≫ singleMap (y none))
  have hrow (i : Option Unit) : row i ≫ b' = singleMap (y i) - singleMap (y none) := by
    have e : row i = singleMap (x i) ≫ Cell.plus.inl (single C) (single J) +
        (-singleMap (y i)) ≫ Cell.plus.inr (single C) (single J) := by
      apply Cell.plus.hom_ext <;> simp [row, Preadditive.add_comp]
    rw [e, Preadditive.add_comp, Category.assoc, Category.assoc, Cell.plus.inl_desc,
      Cell.plus.inr_desc, Limits.comp_zero, zero_add, Preadditive.neg_comp, Preadditive.comp_add,
      Preadditive.comp_neg, Category.comp_id]
    simp only [← singleMap_comp, ← Category.assoc, hbase, Category.id_comp]
    abel
  have hdiff : diff y = singleMap (y (some ())) - singleMap (y none) := rfl
  have sq' : Cell.plus.fst T T ≫ diff y = f ≫ b' := by
    apply Cell.plus.hom_ext'
    · rw [Cell.plus.inl_fst_assoc, Cell.plus.inl_desc_assoc, hrow, hdiff]
    · rw [Cell.plus.inr_fst_assoc, Cell.plus.inr_desc_assoc, hrow, sub_self, Limits.zero_comp]
  -- On the components the two composites differ by `π`, by the gluing hypotheses.
  have hb : b ≫ 𝟙 _ ≫ singleMap c = b' ≫ 𝟙 _ ≫ singleMap l + π := by
    rw [Category.id_comp, Category.id_comp]
    apply Cell.plus.hom_ext'
    · rw [Cell.plus.inl_desc_assoc, Preadditive.comp_add, Cell.plus.inl_desc_assoc,
        Cell.plus.inl_desc, Category.id_comp, Limits.zero_comp, zero_add]
    · rw [Cell.plus.inr_desc_assoc, Preadditive.comp_add, Cell.plus.inr_desc_assoc,
        Cell.plus.inr_desc, Preadditive.add_comp, Preadditive.neg_comp, Category.id_comp]
      simp only [Category.assoc, ← singleMap_comp, hc, hl]
      abel
  have E : u ≫ toMarks x ≫ markCellMap c id hc -
      coneMap f (diff y) (Cell.plus.fst T T) b' sq' ≫ toMarks y ≫ markCellMap l id hl =
      coneDesc f π zero ≫ inCone (singleMap (markMap z)) := by
    rw [toMarks, toMarks, coneMap_comp, coneMap_comp, coneMap_comp, coneMap_comp]
    exact coneMap_sub_desc _ _ _ _ _ _ _ _ zero hb
  -- The two maps have the same label part, so they pull back the boundaries alike.
  have hδ : pullB s R 1 u
        (δB s R (diff x) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R ((unitB s R).symm k))) =
      pullB s R 1 (coneMap f (diff y) (Cell.plus.fst T T) b' sq')
        (δB s R (diff y) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R ((unitB s R).symm k))) := by
    rw [← Cell.δS_pullS, ← Cell.δS_pullS]
  have psub {X Y : Cell (SFT S)} (g₁ g₂ : X ⟶ Y) (e : Y.HB s R 1) :
      pullB s R 1 (g₁ - g₂) e = pullB s R 1 g₁ e - pullB s R 1 g₂ e :=
    LinearMap.congr_fun (Cell.pullS_sub ..) e
  apply hu
  rw [hrel, ← E, psub, map_sub, comp rfl, hδ, hk', comp rfl]

/-- Restrict a marked relative lift to the two components. The class on
the line is a boundary. Its coefficient corrects the class on the curve,
with one minus sign. No basis or period is assumed. -/
theorem joining_cone {S : Scheme.{0}} {C J Z : SFT S}
    (x : Option Unit → (SFT.base S ⟶ C)) (y : Option Unit → (SFT.base S ⟶ J))
    (z : Option Unit → (SFT.base S ⟶ Z))
    (c : C ⟶ Z) (l : J ⟶ Z) (hc : ∀ i, x i ≫ c = z (id i))
    (hl : ∀ i, y i ≫ l = z (id i)) (s : S.pt ℂ) (R : Type) [CommRing R]
    (_hJ : Subsingleton ((single J).HB s R 1))
    (a : (cell x).HB s R 1) (d : (Z.markCell z).HB s R 1) :
    let T := single (SFT.base S)
    let row := fun i => Cell.plus.lift (singleMap (x i)) (-singleMap (y i))
    let f := Cell.plus.desc (row (some ())) (row none)
    let b := Cell.plus.desc (𝟙 (single C)) (singleMap J.toBase ≫ singleMap (x none))
    let π := Cell.plus.desc (singleMap c) (singleMap l)
    ∀ (sq : Cell.plus.fst T T ≫ diff x = f ≫ b) (zero : f ≫ π = 0),
      let u := coneMap f (diff x) (Cell.plus.fst T T) b sq
      Function.Injective (pullB s R 1 u) →
      pullB s R 1 u a =
        pullB s R 1 (coneDesc f π zero ≫ inCone (singleMap (markMap z))) d →
      ∃ t : R,
        pullB s R 1 (toMarks y ≫ markCellMap l id hl) d =
          δB s R (diff y) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R t) ∧
        a = pullB s R 1 (toMarks x ≫ markCellMap c id hc) d -
          δB s R (diff x) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R t) := by
  exact joining_cone_of_contraction x y z c l hc hl s R a d

end SectionConjecture.LogBound.PlaneAnchor.Relative
