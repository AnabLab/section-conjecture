import SectionConjecture.LogBound.PlaneAnchor.ReturnPull
import SectionConjecture.LogBound.PlaneAnchor.ClosedRowValue
import SectionConjecture.LogBound.PlaneAnchor.JoiningRowValue

/-!
# The marked rows after contraction

The class of the plane loop is required to come from the reduced
incidence cone. On a closing component this forces its restriction
to vanish. Only a path on that component between the two given
marks is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell SFT Betti
open SectionConjecture.LogBound.AbelianPanel.TwoMarks

/-- The joining formula with hypotheses local to the path. -/
def JoiningPathValue : Prop :=
  ∀ {S : Scheme.{0}} {C J Z : SFT S}
    (x : Option Unit → (SFT.base S ⟶ C)) (y : Option Unit → (SFT.base S ⟶ J))
    (z : Option Unit → (SFT.base S ⟶ Z))
    (c : C ⟶ Z) (l : J ⟶ Z) (_hc : ∀ i, x i ≫ c = z (id i))
    (_hl : ∀ i, y i ≫ l = z (id i)) (s : S.pt ℂ)
    (p : Route x s) (q : Route y s) (u v : Route z s)
    (_hu : ∀ t, u t = c.an s (p t)) (_hv : ∀ t, v t = l.an s (q t))
    (R : Type) [CommRing R]
    (a : (cell x).HB s R 1) (w : (single Z).HB s R 1),
    let T := single (SFT.base S)
    let row := fun i => Cell.plus.lift (singleMap (x i)) (-singleMap (y i))
    let f := Cell.plus.desc (row (some ())) (row none)
    let b := Cell.plus.desc (𝟙 (single C)) (singleMap J.toBase ≫ singleMap (x none))
    let π := Cell.plus.desc (singleMap c) (singleMap l)
    ∀ (sq : Cell.plus.fst T T ≫ diff x = f ≫ b) (zero : f ≫ π = 0),
      let r := coneMap f (diff x) (Cell.plus.fst T T) b sq
      pullB s R 1 r a = pullB s R 1 (coneDesc f π zero) w →
      loopValue (u.symm.trans v) (singleB s R 1 Z w) = -read x s R p a

/-- Restrict the contraction identity to J to
obtain the vanishing used in joining_cone_of_contraction. For injectivity on the
two-mark cone, the kernel on the curve consists of boundaries. The
path q identifies the two evaluations on degree-zero classes of J,
so no extra boundary dies in the larger cone.
See trperiod, Lemma `lem:gen`. -/
theorem joining_path_value : JoiningPathValue := by
  intro S C J Z x y z c l hc hl s p q u v hu hv R _ a w T row f b π sq zero r hra
  have hy : ∀ d, pullB s R 0 (diff y) d = 0 := by
    intro d
    let t := (unitB s R).symm (pullB s R 0 (diff y) d)
    have van : δB s R (diff y) (zero_add 1) (unitB s R t) = 0 := by
      apply (exact_pullS_δS (SFT.anFunctor s) R (diff y) (zero_add 1) _).mpr
      exact ⟨d, ((unitB s R).apply_symm_apply _).symm⟩
    have ht : t = 0 := by
      rw [← read_boundary y s R q t, van, map_zero]
    exact (unitB s R).symm.injective (ht.trans (map_zero _).symm)
  have hr : Function.Injective (pullB s R 1 r) := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have h₁ : pullB s R 1 (inCone (diff x)) g = 0 := by
      have hin : Cell.plus.inl (single C) (single J) ≫ inCone f ≫ r = inCone (diff x) := by
        rw [show r = coneMap f (diff x) (Cell.plus.fst T T) b sq from rfl,
          inCone_coneMap, ← Category.assoc, Cell.plus.inl_desc, Category.id_comp]
      rw [← hin, pullS_comp_apply, pullS_comp_apply, hg, map_zero, map_zero]
    obtain ⟨t, rfl⟩ := (exact_δS_pullS (SFT.anFunctor s) R (diff x) (zero_add 1) g).mp h₁
    have h₂ : δB s R f (zero_add 1) (pullB s R 0 (Cell.plus.fst T T) t) = 0 := by
      rw [δS_pullS _ _ f (diff x) _ _ sq, hg]
    obtain ⟨d, hd⟩ := (exact_pullS_δS (SFT.anFunctor s) R f (zero_add 1) _).mp h₂
    let h := Cell.plus.inl T T - Cell.plus.inr T T
    have hfst : h ≫ Cell.plus.fst T T = 𝟙 T := by
      simp [h, Preadditive.sub_comp]
    have hf : h ≫ f = diff x ≫ Cell.plus.inl _ (single J) -
        diff y ≫ Cell.plus.inr (single C) _ := by
      apply Cell.plus.hom_ext <;>
        simp [h, f, row, diff, singleZ_sub, singleZ_of, Preadditive.sub_comp]
      abel
    have ht : pullB s R 0 (diff x) (pullB s R 0 (Cell.plus.inl _ (single J)) d) = t := by
      have hh : pullB s R 0 (h ≫ f) d = t := by
        rw [pullS_comp_apply, hd, ← pullS_comp_apply, hfst, pullS_id, LinearMap.id_apply]
      rw [hf, Cell.pullB, pullS_sub, LinearMap.sub_apply, pullS_comp_apply, pullS_comp_apply, hy,
        sub_zero] at hh
      exact hh
    exact (exact_pullS_δS (SFT.anFunctor s) R (diff x) (zero_add 1) t).mpr ⟨_, ht⟩
  obtain ⟨⟨d, hd⟩, JR⟩ := joining_read x y z c l hc hl s p q u v hu hv R w
  have key : pullB s R 1 r a =
      pullB s R 1 (coneDesc f π zero ≫ inCone (singleMap (markMap z))) d := by
    rw [hra, Cell.pullS_comp_apply, hd]
  obtain ⟨t, ht₁, ht₂⟩ := joining_cone_of_contraction x y z c l hc hl s R a d sq zero hr key
  rw [JR d hd, ht₁, read_boundary, ht₂, map_sub, read_boundary]
  abel

namespace IncidenceSpread

open Matrix PeriodBounds MarkedSystems GeometricFamilies Geo

variable {H : Hall} {I : IncidenceSpread H} {o a B : Type}
  [Fintype o] [Fintype a] [Fintype B] [DecidableEq o] [DecidableEq a] [DecidableEq B]
  {Y : I.Face o a B} {M : I.Marked} {s : H.Mark} {U : AffinePart Y}

local notation "G" => ((o ⊕ a) ⊕ Unit)
local notation "N" => (G ⊕ B ⊕ G)

/-- Restrict SameClass along the labels at t. Use zero on the label
part for a component loop, the O label for a self-node and the A or
Q label for an attachment. In the first two cases use closed_row_value
on the fibre. In the last two use the selected label together with P
in the full cone and apply the joining formula. Transport the marked
read by naturality of relative path evaluation and use Paths.read.
The label map is common to all columns.
See trperiod, Lemma `lem:gen`. -/
theorem Paths.return_reading (joined : JoiningPathValue)
    {p : G → ℤ} {A : Matrix N M.c ℚ}
    (paths : Paths (B := B) M Y.eo Y.ea s (Y.view s) p A) (t : B ⊕ G)
    (L : (paths.ret t).Lift U) :
    ∃ (i : Along (single (SFT.base (Sp ℂ)))
      (((single I.O).plus (single I.A)).plus (single (SFT.base (Sp H.A)))) (Sp.map (H.eval s)))
      (e : i.Comm (Along.singleCart L.c) (diff L.x) U.g),
      ∀ l, A (.inr t) l =
        -reading (coneMap U.g I.cone (𝟙 _) (singleMap U.j) U.sq)
          (Along.cone _ _ _ _ e) L.p ℚ (M.m.b s l) := by
  sorry

end IncidenceSpread

end SectionConjecture.LogBound.PlaneAnchor.Relative
