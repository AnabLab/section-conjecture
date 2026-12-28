import SectionConjecture.LogBound.AbelianPanel.Paths
import SectionConjecture.LogBound.PlaneAnchor.ContractAttachment

/-!
# Select the ordered joining rows from a labelled incidence diagram

For C2.16a of #2721 and doubt 6 of #3672. In the order Q then P, the
contracted row is Q minus P. Its positive graph class on Q to P is
−δ(1). The component comparison keeps the full normalization component.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell SFT
open SectionConjecture.LogBound.AbelianPanel.TwoMarks

/-- Pull the actual comparison in the full incidence cone back to the
two attachment rows and to the component. Extra rows are arbitrary.
The right map is the composite through the normalization diagram. -/
theorem incidence_rows {S : Scheme.{0}} {C J Z : SFT S}
    (x : Option Unit → (SFT.base S ⟶ C)) (y : Option Unit → (SFT.base S ⟶ J))
    (c : C ⟶ Z) (l : J ⟶ Z) (s : S.pt ℂ) (R : Type) [CommRing R]
    {K E N : Cell (SFT S)}
    (f : K.plus (single (SFT.base S)) ⟶ (single C).plus (single J))
    (a : single (SFT.base S) ⟶ K)
    (d : E ⟶ N) (α : K.plus (single (SFT.base S)) ⟶ E)
    (β : (single C).plus (single J) ⟶ N) (π : N ⟶ single Z)
    (w : α ≫ d = f ≫ β) (zero : d ≫ π = 0)
    (hπ : β ≫ π = Cell.plus.desc (singleMap c) (singleMap l)) :
    let T := single (SFT.base S)
    let row := fun i => Cell.plus.lift (singleMap (x i)) (-singleMap (y i))
    let f₂ := Cell.plus.desc (row (some ())) (row none)
    let b := Cell.plus.desc (𝟙 (single C)) (singleMap J.toBase ≫ singleMap (x none))
    let g := Cell.plus.inl K T ≫ f ≫ b
    let r := Cell.plus.desc (singleMap c) (singleMap l)
    a ≫ Cell.plus.inl K T ≫ f = row (some ()) →
    Cell.plus.inr K T ≫ f = row none →
    ∀ (sq : Cell.plus.fst K T ≫ g = f ≫ b)
      (A : (cone g).HB s R 1) (B : (single Z).HB s R 1),
    pullB s R 1 (coneMap f g (Cell.plus.fst K T) b sq) A =
      pullB s R 1 (coneMap f d α β w ≫ coneDesc d π zero) B →
    pullB s R 1 (inCone g) A = pullB s R 1 (singleMap c) B ∧
    ∃ (h : a ≫ g = diff x ≫ 𝟙 (single C)) (sq₂ : Cell.plus.fst T T ≫ diff x = f₂ ≫ b)
      (hz : f₂ ≫ r = 0),
      pullB s R 1 (coneMap f₂ (diff x) (Cell.plus.fst T T) b sq₂)
        (pullB s R 1 (coneMap (diff x) g a (𝟙 _) h) A) =
      pullB s R 1 (coneDesc f₂ r hz) B := by
  intro T row f₂ b g r hQ hP sq A B hAB
  have comp {X Y W : Cell (SFT S)} {u : X ⟶ Y} {v : Y ⟶ W} {w : X ⟶ W} (h : u ≫ v = w)
      (i : ℤ) (y : W.HB s R i) := ContractAttachment.pullB_comp s R h i y
  -- Any endomorphism of the base over itself is the identity.
  have hbase (u : SFT.base S ⟶ J) : u ≫ J.toBase = 𝟙 _ :=
    (SFT.hom_base _).trans (SFT.hom_base _).symm
  have hdiff : diff x = singleMap (x (some ())) - singleMap (x none) := rfl
  -- After `b`, the row of a mark is that mark minus `P`.
  have hrow (i : Option Unit) : row i ≫ b = singleMap (x i) - singleMap (x none) := by
    have e : row i = singleMap (x i) ≫ Cell.plus.inl (single C) (single J) +
        (-singleMap (y i)) ≫ Cell.plus.inr (single C) (single J) := by
      apply Cell.plus.hom_ext <;> simp [row, Preadditive.add_comp]
    rw [e, Preadditive.add_comp, Category.assoc, Category.assoc, Cell.plus.inl_desc,
      Cell.plus.inr_desc, Category.comp_id, Preadditive.neg_comp, ← singleMap_comp,
      ← singleMap_comp, ← Category.assoc, hbase, Category.id_comp, sub_eq_add_neg]
  have hr : r = β ≫ π := hπ.symm
  have hfr : f ≫ r = 0 := by
    rw [hr, ← Category.assoc, ← w, Category.assoc, zero, Limits.comp_zero]
  have h : a ≫ g = diff x ≫ 𝟙 (single C) := by
    change a ≫ Cell.plus.inl K T ≫ f ≫ b = _
    rw [← Category.assoc, ← Category.assoc, Category.assoc a, hQ, hrow, Category.comp_id, hdiff]
  have sq₂ : Cell.plus.fst T T ≫ diff x = f₂ ≫ b := by
    apply Cell.plus.hom_ext'
    · rw [Cell.plus.inl_fst_assoc, Cell.plus.inl_desc_assoc, hrow, hdiff]
    · rw [Cell.plus.inr_fst_assoc, Cell.plus.inr_desc_assoc, hrow, sub_self,
        Limits.zero_comp]
  have hz : f₂ ≫ r = 0 := by
    apply Cell.plus.hom_ext'
    · rw [Cell.plus.inl_desc_assoc, ← hQ, Category.assoc, Category.assoc, hfr,
        Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]
    · rw [Cell.plus.inr_desc_assoc, ← hP, Category.assoc, hfr, Limits.comp_zero,
        Limits.comp_zero]
  -- The two rows map into the incidence diagram by `a` and the identity.
  let m : T.plus T ⟶ K.plus T := Cell.plus.desc (a ≫ Cell.plus.inl K T) (Cell.plus.inr K T)
  have hm : m ≫ f = f₂ ≫ 𝟙 _ := by
    rw [Category.comp_id]
    apply Cell.plus.hom_ext'
    · rw [Cell.plus.inl_desc_assoc, Category.assoc, hQ, Cell.plus.inl_desc]
    · rw [Cell.plus.inr_desc_assoc, hP, Cell.plus.inr_desc]
  have hbl : Cell.plus.inl (single C) (single J) ≫ b = 𝟙 _ := Cell.plus.inl_desc _ _
  have e₁ : (Cell.plus.inl (single C) (single J) ≫ inCone f) ≫
      coneMap f g (Cell.plus.fst K T) b sq = inCone g := by
    rw [Category.assoc, inCone_coneMap, reassoc_of% hbl]
  have e₂ : (Cell.plus.inl (single C) (single J) ≫ inCone f) ≫
      (coneMap f d α β w ≫ coneDesc d π zero) = singleMap c := by
    rw [Category.assoc, inCone_coneMap_assoc, inCone_desc, hπ, Cell.plus.inl_desc]
  have e₃ : coneMap f₂ f m (𝟙 _) hm ≫ coneMap f g (Cell.plus.fst K T) b sq =
      coneMap f₂ (diff x) (Cell.plus.fst T T) b sq₂ ≫ coneMap (diff x) g a (𝟙 _) h := by
    rw [coneMap_comp, coneMap_comp]
    congr 1
    · apply Cell.plus.hom_ext'
      · rw [Cell.plus.inl_desc_assoc, Category.assoc, Cell.plus.inl_fst, Category.comp_id,
          Cell.plus.inl_fst_assoc]
      · rw [Cell.plus.inr_desc_assoc, Cell.plus.inr_fst, Cell.plus.inr_fst_assoc,
          Limits.zero_comp]
    · rw [Category.id_comp, Category.comp_id]
  have e₄ : coneMap f₂ f m (𝟙 _) hm ≫ (coneMap f d α β w ≫ coneDesc d π zero) =
      coneDesc f₂ r hz := by
    rw [← Category.assoc, coneMap_comp]
    ext (i|i) j
    · simp [comp_f, Fintype.sum_sum_type]
    · simp [comp_f, Fintype.sum_sum_type, hr]
  refine ⟨?_, h, sq₂, hz, ?_⟩
  · have h₁ := congrArg (pullB s R 1 (Cell.plus.inl (single C) (single J) ≫ inCone f)) hAB
    rwa [comp e₁, comp e₂] at h₁
  · rw [comp rfl, ← comp e₃, hAB, comp e₄]

end SectionConjecture.LogBound.PlaneAnchor.Relative
