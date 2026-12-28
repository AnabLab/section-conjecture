import SectionConjecture.LogBound.AbelianPanel.DivisionPull

/-!
# Pulling a two-section class back on a geometric fibre

For #2720, relativepaths 23–53. Compare the image of a path to a
division point with a path supplied on an auxiliary group. Only
equality of their displacements is needed. Over coefficients killed
by the level, the reading determines the whole pullback.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Cell AGp Geo

namespace SectionConjecture.LogBound.AbelianPanel.TwoMarks

open SFT Betti

variable {S : Scheme.{0}} {s : S.pt ℂ} {R : Type} [CommRing R]

section Naturality

variable {X Y : SFT S} {x : Option Unit → (SFT.base S ⟶ X)}
    {y : Option Unit → (SFT.base S ⟶ Y)} (f : X ⟶ Y) (hf : ∀ i, x i ≫ f = y i)

/-- The two-section map over an arbitrary base, including a single fibre. -/
def mapSections : cell x ⟶ cell y :=
  coneMap _ _ (𝟙 _) (singleMap f) (by
    simp only [Category.id_comp, diff, singleZ_sub, singleZ_of, Preadditive.sub_comp,
      ← singleMap_comp, hf])

include hf in
private lemma mapMarks_square :
    𝟙 (markObj S (Option Unit)) ≫ markMap y = markMap x ≫ f := by
  simpa only [markReindex_id] using (markMap_square (x := x) (y := y) f id hf)

/-- The mapped path has precisely the two prescribed endpoints. -/
def mapRoute (p : Route x s) : Route y s :=
  let e := SFT.Hom.anSquare s (mapMarks_square f hf)
  (p.map (f.an s).continuous).cast (DFunLike.congr_fun e (markPt s (Option Unit) none)).symm
    (DFunLike.congr_fun e (markPt s (Option Unit) (some ()))).symm

set_option maxHeartbeats 400000 in
theorem read_mapSections (p : Route x s) (a : (cell y).HB s R 1) :
    read x s R p (pullB s R 1 (mapSections f hf) a) = read y s R (mapRoute f hf p) a := by
  obtain ⟨b, rfl⟩ := (bijective y s R).2 a
  let g := pairMap (markMap x) (markMap y) (𝟙 _) f (mapMarks_square f hf)
  have comm : mapSections f hf ≫ toMarks y = toMarks x ≫ g := by
    unfold mapSections toMarks g pairMap
    erw [coneMap_comp, coneMap_comp]
    simp only [Category.id_comp, Category.comp_id, singleMap_id]
  have h : pullB s R 1 (mapSections f hf) (pullB s R 1 (toMarks y) b) =
      pullB s R 1 (toMarks x) (pullB s R 1 g b) := by
    unfold pullB
    rw [← pullS_comp_apply, ← pullS_comp_apply, comm]
  rw [h, read_pull, read_pull]
  dsimp only [g]
  rw [pairB_pullB]
  exact relValue_pull ((markMap x).an s) ((markMap y).an s) (f.an s)
    (SFT.Hom.an (𝟙 (markObj S (Option Unit))) s) (SFT.Hom.anSquare s (mapMarks_square f hf))
    p (mapRoute f hf p) (fun _ => rfl) _

theorem restrict_mapSections (a : (cell y).HB s R 1) :
    pullB s R 1 (inCone (diff x)) (pullB s R 1 (mapSections f hf) a) =
      pullB s R 1 (singleMap f) (pullB s R 1 (inCone (diff y)) a) := by
  unfold pullB mapSections
  rw [← pullS_comp_apply, ← pullS_comp_apply, inCone_coneMap]

end Naturality

variable {G : AGp S} [ExpTheory] [PreconnectedSpace (G.pt s)]
    {x y : Option Unit → (SFT.base S ⟶ G.alg)}

/-- Comparing two paths with the same endpoints leaves an absolute loop. -/
theorem read_sub (p q : Route y s) (a : (cell y).HB s R 1) :
    read y s R p a - read y s R q a =
      (G.bettiRule s).Z (pullB s R 1 (inCone (diff y)) a)
        (loopLog (G := G) (s := s) (p.trans q.symm)) := by
  obtain ⟨b, rfl⟩ := (bijective y s R).2 a
  rw [read_pull, read_pull, restrict, Z_bettiRule]
  erw [hBetti_loopLog]
  have he := relValue_loop ((markMap y).an s) (p.trans q.symm) (pairB s R 1 (markMap y) b)
  rw [relValue_trans, relValue_symm, ← sub_eq_add_neg, ← πH_apply, πH_pairB] at he
  exact he

omit [PreconnectedSpace (G.pt s)] in
/-- A change of group sends the logarithm of a path forward by the differential. -/
theorem mapRoute_log {T : AGp S} {u : Option Unit → (SFT.base S ⟶ T.alg)}
    (f : T ⟶ G) (hf : ∀ i, u i ≫ f.alg = y i) (p : Route u s) :
    pathLog (G := G) (s := s) (mapRoute f.alg hf p) =
      f.d s (pathLog (G := T) (s := s) p) := by
  refine Eq.trans ?_ (pathLog_pt f p)
  exact pathLog_congr fun t => alg_pt f (p t)

/-- The difference of paths with equal logarithms is a zero period. -/
lemma read_eq_of_pathLog (p q : Route y s)
    (h : pathLog (G := G) (s := s) p = pathLog (G := G) (s := s) q)
    (a : (cell y).HB s R 1) : read y s R p a = read y s R q a := by
  have hz : loopLog (G := G) (s := s) (p.trans q.symm) = 0 := by
    apply Subtype.ext
    change pathLog (G := G) (s := s) (p.trans q.symm) = 0
    erw [pathLog_trans (G := G) (s := s) p q.symm, pathLog_symm (G := G) (s := s) q,
      h, add_neg_cancel]
  apply sub_eq_zero.mp
  rw [read_sub (G := G) p q a, hz, map_zero]

variable (N : ℕ) (hx : ∀ i, x i ≫ (N • 𝟙 G).alg = y i)
    {T : AGp S} {u : Option Unit → (SFT.base S ⟶ T.alg)}
    (f : T ⟶ G) (hu : ∀ i, u i ≫ f.alg = y i)
    (p : Route x s) (q : Route u s)
    (hp : N • pathLog (G := G) (s := s) p = f.d s (pathLog (G := T) (s := s) q))

include hp in
set_option maxHeartbeats 400000 in
/-- The two paths have the same relative reading after pushforward. -/
theorem division_read (a : (cell y).HB s R 1) :
    read x s R p (pullB s R 1 (mapSections (N • 𝟙 G).alg hx) a) =
      read u s R q (pullB s R 1 (mapSections f.alg hu) a) := by
  rw [read_mapSections, read_mapSections]
  apply read_eq_of_pathLog (G := G)
  refine (mapRoute_log (s := s) (N • 𝟙 G) hx p).trans
    (Eq.trans ?_ (mapRoute_log (s := s) f hu q).symm)
  rw [d_nsmul, d_id, LinearMap.smul_apply, LinearMap.id_apply]
  exact hp

omit [ExpTheory] in
/-- A vanishing absolute restriction leaves just the boundary
of the observed path value. -/
theorem boundary_of_read {X : SFT S} {v : Option Unit → (SFT.base S ⟶ X)}
    (r : Route v s) (a : (cell v).HB s R 1)
    (h : pullB s R 1 (inCone (diff v)) a = 0) :
    a = δB s R (diff v) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R (read v s R r a)) := by
  have ex := exact_δS_pullS (SFT.anFunctor s) R (diff v) (show (0 : ℤ) + 1 = 1 from rfl)
  obtain ⟨w, hw⟩ := (ex a).mp h
  obtain ⟨t, rfl⟩ := (unitB s R).surjective w
  change δB s R (diff v) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R t) = a at hw
  rw [← hw, read_boundary]

include hp in
/-- Multiplication by N has only the boundary row on this fibre.
Compute that row by the specified path on the auxiliary group. -/
theorem finite_division (hN : (N : R) = 0) (a : (cell y).HB s R 1) :
    pullB s R 1 (mapSections (N • 𝟙 G).alg hx) a =
      δB s R (diff x) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R
        (read u s R q (pullB s R 1 (mapSections f.alg hu) a))) := by
  rw [← division_read N hx f hu p q hp]
  apply boundary_of_read
  rw [restrict_mapSections, pullB_nsmul, ← Nat.cast_smul_eq_nsmul R, hN, zero_smul]

end SectionConjecture.LogBound.AbelianPanel.TwoMarks
