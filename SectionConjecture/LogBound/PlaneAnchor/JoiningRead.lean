import SectionConjecture.LogBound.AbelianPanel.Paths

/-!
# Read a joining loop through the marked pair

C2.16a, #2721 and doubt 6 of #3672. The labels none and some () mean
P and Q. Traverse Q to P on the curve and P to Q on the joining line.
This orientation reads the graph generator −δ(1) as +1 after contraction.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell SFT Betti
open SectionConjecture.LogBound.AbelianPanel.TwoMarks

/-- A relative path value depends only on the endpoints and the points of the path. -/
private lemma relValue_congr {D X A : Type} [TopologicalSpace D] [TopologicalSpace X]
    [AddCommGroup A] (u : C(D, X)) {x y x' y' : D} (hx : x = x') (hy : y = y')
    (p : Path (u x) (u y)) (p' : Path (u x') (u y')) (h : ∀ t, p t = p' t)
    (a : relCohom A u 1) : relValue u p a = relValue u p' a := by
  subst hx hy
  rw [show p = p' from Path.ext (funext h)]

/-- Read the two paths with the *same* relative lift of the class on Z.
No smoothness or separation of the images of the two labels is required. -/
theorem joining_read {S : Scheme.{0}} {C J Z : SFT S}
    (x : Option Unit → (SFT.base S ⟶ C)) (y : Option Unit → (SFT.base S ⟶ J))
    (z : Option Unit → (SFT.base S ⟶ Z))
    (c : C ⟶ Z) (l : J ⟶ Z) (hc : ∀ i, x i ≫ c = z (id i))
    (hl : ∀ i, y i ≫ l = z (id i)) (s : S.pt ℂ)
    (p : Route x s) (q : Route y s) (u v : Route z s)
    (hu : ∀ t, u t = c.an s (p t)) (hv : ∀ t, v t = l.an s (q t))
    (R : Type) [CommRing R] (a : (single Z).HB s R 1) :
    let forget := inCone (singleMap (markMap z))
    (∃ b, pullB s R 1 forget b = a) ∧
    ∀ b, pullB s R 1 forget b = a →
      loopValue (u.symm.trans v) (singleB s R 1 Z a) =
        read y s R q (pullB s R 1 (toMarks y ≫ markCellMap l id hl) b) -
        read x s R p (pullB s R 1 (toMarks x ≫ markCellMap c id hc) b) := by
  intro forget
  -- The marked source has no first cohomology, so the class lifts.
  have : Nonempty ((SFT.base S).pt s) := ⟨SFT.basePt _⟩
  have : Subsingleton (Betti.cohom R ((SFT.base S).pt s) 1) :=
    Betti.cohom_subsingleton_contractible (by decide)
  have := (singleB s R 1 (SFT.base S)).injective.subsingleton
  have surj : Function.Surjective (pullB s R 1 (inCone (singleMap (markMap z)))) :=
    Cx.surj_of_exact_zero ((coneLES (Betti.via (anFunctor s) R) (singleMap (markMap z))).mid 1)
      (bijective_pullB_markIn s R (Option Unit) 1).1.subsingleton
  refine ⟨surj a, fun b hb => ?_⟩
  -- Each component path reads the class on `Z` along its image.
  have side {W : SFT S} (k : W ⟶ Z) (m : Option Unit → (SFT.base S ⟶ W))
      (hk : ∀ i, m i ≫ k = z (id i)) (r : Route m s) (r' : Route z s)
      (hr : ∀ t, r' t = k.an s (r t)) :
      read m s R r (pullB s R 1 (toMarks m ≫ markCellMap k id hk) b) =
        relValue ((markMap z).an s) r' (pairB s R 1 (markMap z) b) := by
    let g := (markReindex S (id : Option Unit → Option Unit)).an s
    have hg (e) : g e = e := by unfold g; rw [markReindex_id]; rfl
    have w : (k.an s).comp ((markMap m).an s) = ((markMap z).an s).comp g :=
      SFT.Hom.anSquare s (markMap_square _ _ hk)
    have eq : pairB s R 1 (markMap m) (pullB s R 1 (markCellMap k id hk) b) =
        (relPull R ((markMap m).an s) ((markMap z).an s) (k.an s) g w).H 1
          (pairB s R 1 (markMap z) b) :=
      pairB_pullB s R 1 _ _ _ _ (markMap_square _ _ hk) b
    let r'' : Path ((markMap z).an s (g (markPt s (Option Unit) none)))
        ((markMap z).an s (g (markPt s (Option Unit) (some ())))) :=
      (r.map (k.an s).continuous).cast (DFunLike.congr_fun w.symm _)
        (DFunLike.congr_fun w.symm _)
    rw [Cell.pullS_comp_apply, read_pull, eq, relValue_pull _ _ _ _ _ r r'' (fun _ => rfl)]
    exact relValue_congr _ (hg _) (hg _) r'' r' (fun t => (hr t).symm) _
  have hπ : singleB s R 1 Z a = πH R ((markMap z).an s) 1 (pairB s R 1 (markMap z) b) := by
    rw [πH_pairB, ← hb]
  rw [side l y hl q v hv, side c x hc p u hu, hπ, πH_apply, ← relValue_loop, relValue_trans,
    relValue_symm, neg_add_eq_sub]

end SectionConjecture.LogBound.PlaneAnchor.Relative
