import SectionConjecture.LogBound.PlaneAnchor.JoiningCone
import SectionConjecture.LogBound.PlaneAnchor.JoiningRead

/-!
# Closed rows of the incidence cone
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell SFT Betti
open SectionConjecture.LogBound.AbelianPanel.TwoMarks

/-- Two cone maps with equal first components differ by a descent through the cone. -/
private lemma coneMap_sub_desc_of_eq {S : Scheme.{0}} {A B A' B' : Cell (SFT S)} (f : A ⟶ B)
    (f' : A' ⟶ B') (a₁ a₂ : A ⟶ A') (b₁ b₂ g : B ⟶ B') (h₁ : a₁ ≫ f' = f ≫ b₁)
    (h₂ : a₂ ≫ f' = f ≫ b₂) (hz : f ≫ g = 0) (ha : a₁ = a₂) (hb : b₁ = b₂ + g) :
    coneMap f f' a₁ b₁ h₁ - coneMap f f' a₂ b₂ h₂ = coneDesc f g hz ≫ inCone f' := by
  subst ha hb
  ext (i|i) (j|j) <;> simp [Cell.comp_f]

/-- For either a self-node or a component loop, the two labels have
the same image in Z. Read the loop of the singular curve on the
contracted row with the order second to first. -/
theorem closed_row_value {S : Scheme.{0}} {C Z : SFT S}
    (x : Option Unit → (SFT.base S ⟶ C))
    (c : C ⟶ Z) (z : SFT.base S ⟶ Z) (hc : ∀ i, x i ≫ c = z)
    (zero : diff x ≫ singleMap c = 0)
    (s : S.pt ℂ) (p : Route x s) {o : Z.pt s} (u : Path o o)
    (hu : ∀ t, u t = c.an s (p.symm t))
    (R : Type) [CommRing R] (w : (single Z).HB s R 1) :
    loopValue u (singleB s R 1 Z w) =
      -read x s R p (pullB s R 1 (coneDesc (diff x) (singleMap c) zero) w) := by
  -- Mark the base twice by the identity, and `Z` twice at `z`.
  obtain ⟨y, hy⟩ : ∃ y : Option Unit → (SFT.base S ⟶ SFT.base S), ∀ i, y i = 𝟙 _ :=
    ⟨fun _ => 𝟙 _, fun _ => rfl⟩
  obtain ⟨z', hz'⟩ : ∃ z' : Option Unit → (SFT.base S ⟶ Z), ∀ i, z' i = z :=
    ⟨fun _ => z, fun _ => rfl⟩
  have hc' : ∀ i, x i ≫ c = z' (id i) := fun i => (hc i).trans (hz' i).symm
  have hl : ∀ i, y i ≫ z = z' (id i) := fun i => by
    rw [hy i, Category.id_comp]
    exact (hz' i).symm
  -- Both marks of `Z` lie over the point `z`.
  have hz0 (i : Option Unit) :
      (markMap z').an s (markPt s (Option Unit) i) = z.an s (SFT.basePt s) := by
    first
    | (rw [AlgebraicGeometry.SFT.Hom.an_apply, AlgebraicGeometry.SFT.Hom.an_apply,
        AlgebraicGeometry.SFT.markMap_pt, hz']; done)
    | (simp only [AlgebraicGeometry.SFT.Hom.an_apply, AlgebraicGeometry.SFT.markMap_pt, hz'];
        done)
    | (rw [← hz' i, ← AlgebraicGeometry.SFT.markIn_markMap z' i,
        AlgebraicGeometry.SFT.comp_an]; rfl)
  have e : (markMap z').an s (markPt s (Option Unit) (some ())) =
      (markMap z').an s (markPt s (Option Unit) none) := (hz0 _).trans (hz0 _).symm
  have hm : markMap x ≫ c = markMap z' := by
    apply AlgebraicGeometry.SFT.mark_ext
    intro i
    rw [AlgebraicGeometry.SFT.markIn_markMap_assoc, AlgebraicGeometry.SFT.markIn_markMap, hc,
      hz']
  have hpt (m) : (markMap z').an s m = c.an s ((markMap x).an s m) := by
    rw [← hm, AlgebraicGeometry.SFT.comp_an, ContinuousMap.comp_apply]
  -- The routes: the image of `p`, a constant route on the base, and a constant route on `Z`.
  obtain ⟨q⟩ : Nonempty (Route y s) := ⟨(Path.refl _).cast rfl (Subsingleton.elim _ _)⟩
  obtain ⟨u', hu'⟩ : ∃ u' : Route z' s, ∀ t, u' t = c.an s (p t) :=
    ⟨(p.map (c.an s).continuous).cast (hpt _) (hpt _), fun _ => rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : Route z' s,
      ∀ t, v' t = (markMap z').an s (markPt s (Option Unit) none) :=
    ⟨(Path.refl _).cast rfl e, fun _ => rfl⟩
  have hv'' : ∀ t, v' t = z.an s (q t) := fun t => by
    rw [hv' t, hz0, Subsingleton.elim (q t) (SFT.basePt s)]
  -- The joining reading with `J` the base and `l = z`.
  have JR : (∃ b, pullB s R 1 (inCone (singleMap (markMap z'))) b = w) ∧
      ∀ b, pullB s R 1 (inCone (singleMap (markMap z'))) b = w →
        loopValue ((u'.symm.cast rfl e).trans (v'.cast e rfl)) (singleB s R 1 Z w) =
          read y s R q (pullB s R 1 (toMarks y ≫ markCellMap z id hl) b) -
            read x s R p (pullB s R 1 (toMarks x ≫ markCellMap c id hc') b) :=
    joining_read x y z' c z hc' hl s p q u' v' hu' hv'' R w
  obtain ⟨⟨d, hd⟩, JR⟩ := JR
  -- The loop `u` is the reversed image of `p`; the constant route contributes nothing.
  have hloop : loopValue u (singleB s R 1 Z w) =
      loopValue ((u'.symm.cast rfl e).trans (v'.cast e rfl)) (singleB s R 1 Z w) := by
    rw [loopValue_trans, loopValue_congr (p := v'.cast e rfl)
      (q := Path.refl ((markMap z').an s (markPt s (Option Unit) (some ()))))
      (fun t => (hv' t).trans e.symm), loopValue_refl, add_zero]
    exact DFunLike.congr_fun (loopValue_congr (p := u) (q := u'.symm.cast rfl e)
      (fun t => (hu t).trans (hu' (unitInterval.symm t)).symm)) _
  -- The base has no first cohomology.
  have : Nonempty ((SFT.base S).pt s) := ⟨SFT.basePt _⟩
  have : Subsingleton (Betti.cohom R ((SFT.base S).pt s) 1) :=
    Betti.cohom_subsingleton_contractible (by decide)
  have hT := (singleB s R 1 (SFT.base S)).injective.subsingleton
  -- The cone map to the constant marking.
  have hdy : diff y = 0 := by
    show singleMap (y (some ())) - singleMap (y none) = 0
    rw [hy, hy, sub_self]
  have h₀ : 𝟙 (single (SFT.base S)) ≫ diff y = diff x ≫ 0 := by
    rw [Category.id_comp, Limits.comp_zero, hdy]
  have E : toMarks x ≫ markCellMap c id hc' -
      coneMap (diff x) (diff y) (𝟙 _) 0 h₀ ≫ toMarks y ≫ markCellMap z id hl =
      coneDesc (diff x) (singleMap c) zero ≫ inCone (singleMap (markMap z')) := by
    rw [toMarks, toMarks, coneMap_comp, coneMap_comp, coneMap_comp]
    refine coneMap_sub_desc_of_eq _ _ _ _ _ _ _ _ _ zero ?_ ?_ <;> simp
  have psub {X Y : Cell (SFT S)} (g₁ g₂ : X ⟶ Y) (e : Y.HB s R 1) :
      pullB s R 1 (g₁ - g₂) e = pullB s R 1 g₁ e - pullB s R 1 g₂ e :=
    LinearMap.congr_fun (Cell.pullS_sub ..) e
  have hE : pullB s R 1 (coneDesc (diff x) (singleMap c) zero) w =
      pullB s R 1 (toMarks x ≫ markCellMap c id hc') d -
        pullB s R 1 (coneMap (diff x) (diff y) (𝟙 _) 0 h₀ ≫ toMarks y ≫
          markCellMap z id hl) d := by
    rw [← hd, ← Cell.pullS_comp_apply, ← E, psub]
  -- On the constant marking the class is the boundary of a constant `t`.
  obtain ⟨t, ht⟩ : ∃ t : R, pullB s R 1 (toMarks y ≫ markCellMap z id hl) d =
      δB s R (diff y) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R t) := by
    obtain ⟨k, hk⟩ := (Cell.exact_δS_pullS (SFT.anFunctor s) R (diff y) (zero_add 1)
      (pullB s R 1 (toMarks y ≫ markCellMap z id hl) d)).mp (hT.elim _ _)
    refine ⟨(unitB s R).symm k, ?_⟩
    rw [LinearEquiv.apply_symm_apply]
    exact hk.symm
  have h₁ : read y s R q (pullB s R 1 (toMarks y ≫ markCellMap z id hl) d) = t := by
    rw [ht]
    exact read_boundary y s R q t
  have h₂ : read x s R p (pullB s R 1 (coneMap (diff x) (diff y) (𝟙 _) 0 h₀ ≫ toMarks y ≫
      markCellMap z id hl) d) = t := by
    rw [Cell.pullS_comp_apply, ht, ← Cell.δS_pullS]
    first
    | (rw [Cell.pullS_id, LinearMap.id_apply]; exact read_boundary x s R p t)
    | (rw [ContractAttachment.pullB_id]; exact read_boundary x s R p t)
  rw [hloop, JR d hd, hE, map_sub, h₁, h₂]
  abel

end SectionConjecture.LogBound.PlaneAnchor.Relative
