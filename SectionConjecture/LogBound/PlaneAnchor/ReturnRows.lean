import SectionConjecture.LogBound.PlaneAnchor.AffineEnds
import SectionConjecture.LogBound.PlaneAnchor.ComponentLift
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

section

variable {S : Scheme.{0}} {C J Z : SFT S}

private theorem eval_mark (x : Option Unit → (SFT.base S ⟶ C)) (s : S.pt ℂ)
    (i : Option Unit) : (markMap x).an s (markPt s (Option Unit) i) =
      (x i).an s (SFT.basePt s) := by
  rw [SFT.Hom.an_apply, SFT.markMap_pt, SFT.Hom.an_apply]

/-- Pass to the actual base point of the loop. The two casts change
only the proofs of the endpoints. In particular the sign on the
normalization route is unchanged. -/
theorem JoiningPathValue.actual (joined : JoiningPathValue)
    (x : Option Unit → (SFT.base S ⟶ C)) (y : Option Unit → (SFT.base S ⟶ J))
    (c : C ⟶ Z) (l : J ⟶ Z) (same : ∀ i, x i ≫ c = y i ≫ l)
    (s : S.pt ℂ) (p : Route x s)
    (q : Path ((y none).an s (SFT.basePt s)) ((y (some ())).an s (SFT.basePt s)))
    {o : Z.pt s} (u : Path o (l.an s ((y none).an s (SFT.basePt s))))
    (v : Path (l.an s ((y none).an s (SFT.basePt s))) o)
    (hu : ∀ t, u t = c.an s (p.symm t)) (hv : ∀ t, v t = l.an s (q t))
    (a : (cell x).HB s ℚ 1) (w : (single Z).HB s ℚ 1) :
    let T := single (SFT.base S)
    let row := fun i => Cell.plus.lift (singleMap (x i)) (-singleMap (y i))
    let f := Cell.plus.desc (row (some ())) (row none)
    let b := Cell.plus.desc (𝟙 (single C)) (singleMap J.toBase ≫ singleMap (x none))
    let π := Cell.plus.desc (singleMap c) (singleMap l)
    ∀ (sq : Cell.plus.fst T T ≫ diff x = f ≫ b) (zero : f ≫ π = 0),
      let r := coneMap f (diff x) (Cell.plus.fst T T) b sq
      pullB s ℚ 1 r a = pullB s ℚ 1 (coneDesc f π zero) w →
      loopValue (u.trans v) (singleB s ℚ 1 Z w) = -read x s ℚ p a := by
  intro T row f b π sq zero r key
  let z := fun i => y i ≫ l
  have hz (i : Option Unit) : (markMap z).an s (markPt s (Option Unit) i) =
      l.an s ((y i).an s (SFT.basePt s)) := by
    rw [eval_mark, show z i = y i ≫ l from rfl, SFT.comp_an]
    rfl
  have last : (markMap z).an s (markPt s (Option Unit) (some ())) = o := by
    rw [hz]
    exact (congrArg (l.an s) q.target.symm).trans ((hv 1).symm.trans v.target)
  let Q : Route y s := q.cast (eval_mark y s none) (eval_mark y s (some ()))
  let U : Route z s := u.symm.cast (hz none) last
  let V : Route z s := v.cast (hz none) last
  have hU (t : unitInterval) : U t = c.an s (p t) := by
    change u (unitInterval.symm t) = _
    rw [hu]
    exact congrArg (c.an s) (congrArg (fun q => q t) (Path.symm_symm p))
  have hV (t : unitInterval) : V t = l.an s (Q t) := hv t
  have read := joined x y z c l same (fun _ => rfl) s p Q U V hU hV ℚ a w sq zero key
  have he (t : unitInterval) : (u.trans v) t = (U.symm.trans V) t := by
    simp only [Path.trans_apply]
    split
    · have h (s : unitInterval) : U.symm s = u s := by
        change u.symm.symm s = u s
        rw [Path.symm_symm]
      exact (h _).symm
    · rfl
  exact (congrFun (congrArg DFunLike.coe (loopValue_congr he)) _).trans read

end

namespace IncidenceSpread

open Matrix PeriodBounds MarkedSystems GeometricFamilies Geo

variable {H : Hall} {I : IncidenceSpread H} {o a B : Type}
  [Fintype o] [Fintype a] [Fintype B] [DecidableEq o] [DecidableEq a] [DecidableEq B]
  {Y : I.Face o a B} {M : I.Marked} {s : H.Mark} {U : AffinePart Y}

local notation "G" => ((o ⊕ a) ⊕ Unit)
local notation "N" => (G ⊕ B ⊕ G)

local notation "T" => SFT.base (Sp H.A)
local notation "K" => Cell.plus (Cell.plus (single I.O) (single I.A)) (single T)
local notation "seat₀" => H.seat (H.loc s)

omit [DecidableEq o] [DecidableEq a] [DecidableEq B] in
private lemma label_square (x : Option Unit → (T ⟶ I.C)) (y : Option Unit → (T ⟶ U.V))
    (hx : ∀ i, y i ≫ U.j = x i) (l : single T ⟶ K) (hl : l ≫ U.g = diff y) :
    l ≫ I.cone = diff x ≫ 𝟙 _ := by
  have e : I.cone = U.g ≫ singleMap U.j := (Category.id_comp _).symm.trans U.sq
  rw [e, ← Category.assoc, hl, Category.comp_id]
  change (singleMap (y (some ())) - singleMap (y none)) ≫ singleMap U.j =
    singleMap (x (some ())) - singleMap (x none)
  rw [Preadditive.sub_comp, ← singleMap_comp, ← singleMap_comp, hx, hx]

variable {R : I.Return s (Y.view s)} {z : I.Z.pt (H.seat (H.loc s))}

private lemma self_row (L : R.Lift U) (γ : Path z z) (i : T ⟶ I.O)
    (h₀ : R.atCurve 0 = (i ≫ I.r true).an seat₀ (basePt _))
    (h₁ : R.atCurve 1 = (i ≫ I.r false).an seat₀ (basePt _))
    (proj : ∀ t, γ t = R.atZ t) : L.Computes γ := by
  let x := fun j : Option Unit => i ≫ I.r j.isSome
  let y := fun j : Option Unit => i ≫ U.r j.isSome
  let l : single T ⟶ K := singleMap i ≫ Cell.plus.inl _ (single I.A) ≫ Cell.plus.inl _ (single T)
  have hx (j) : y j ≫ U.j = x j := by simp only [x, y, Category.assoc, U.hr]
  have hl : l ≫ U.g = diff y := by
    rw [U.signed]
    simp only [l, Category.assoc, Cell.plus.inl_desc, Preadditive.comp_sub, singleMap_comp]
    rfl
  have sq := label_square x y hx l hl
  obtain ⟨p, j, e, hp, read⟩ := L.read_on_sections y x hx l hl sq h₀ h₁
  have row : l ≫ Cell.plus.inl K (single T) ≫ I.map =
      diff x ≫ Cell.plus.inl (single I.C) (single I.J) := by
    apply Cell.plus.hom_ext
    · simp only [l, IncidenceSpread.map, Category.assoc, Cell.plus.inl_desc_assoc,
        Cell.plus.lift_fst, Cell.plus.inl_fst, Category.comp_id, Preadditive.comp_sub]
      rfl
    · simp [l, IncidenceSpread.map]
  have same (j : Option Unit) : x j ≫ I.c ≫ I.π = i ≫ I.o ≫ I.i := by
    rw [show x j = i ≫ I.r j.isSome from rfl, Category.assoc, ← Category.assoc (I.r _),
      ← I.ho, Category.assoc I.o, I.branch_π]
  refine ⟨j, e, ?_⟩
  intro a w hw
  obtain ⟨zero, key⟩ := hw.on_closed x l row sq
  refine Eq.trans ?_ (congrArg Neg.neg (read a).symm)
  rw [key]
  exact closed_row_value x (I.c ≫ I.π) _ same zero seat₀ p γ
    (fun t => by rw [hp]; exact proj t) ℚ w

private lemma joining_row (joined : JoiningPathValue) (L : R.Lift U) (γ : Path z z)
    (b : T ⟶ I.C) (k : T ⟶ I.J) (d : T ⟶ U.V) (hd : d ≫ U.j = b)
    (l : single T ⟶ K) (hl : l ≫ U.g = singleMap d - singleMap U.P)
    (row : l ≫ Cell.plus.inl K (single T) ≫ I.map =
      Cell.plus.lift (singleMap b) (-singleMap k))
    (same : b ≫ I.c ≫ I.π = k ≫ I.l ≫ I.π)
    (h : R.joins γ b k) : L.Computes γ := by
  obtain ⟨hb, hP, q, u, v, hu, hv, rfl⟩ := h
  let x := fun j : Option Unit => j.elim I.P (fun _ => b)
  let y := fun j : Option Unit => j.elim I.jP (fun _ => k)
  let y' := fun j : Option Unit => j.elim U.P (fun _ => d)
  have hx : ∀ i, y' i ≫ U.j = x i := by
    rintro (_ | ⟨⟩)
    · exact U.hP
    · exact hd
  have sq := label_square x y' hx l hl
  obtain ⟨p, j, e, hp, read⟩ := L.read_on_sections y' x hx l hl sq hb hP
  have ends : ∀ i, x i ≫ I.c ≫ I.π = y i ≫ I.l ≫ I.π := by
    rintro (_ | ⟨⟩)
    · change I.P ≫ I.c ≫ I.π = I.jP ≫ I.l ≫ I.π
      rw [← Category.assoc, ← I.hPC, Category.assoc, I.branch_π,
        ← Category.assoc I.jP, ← I.hPJ, Category.assoc, I.branch_π]
    · exact same
  refine ⟨j, e, ?_⟩
  intro a w hw
  obtain ⟨_, _, sq₂, zero, key⟩ := hw.on_join x y l rfl rfl row
  refine Eq.trans ?_ (congrArg Neg.neg (read a).symm)
  exact joined.actual x y (I.c ≫ I.π) (I.l ≫ I.π) ends seat₀ p q u v
    (fun t => by rw [hp]; exact hu t) hv _ w sq₂ zero key

private lemma labelled_lift (joined : JoiningPathValue)
    (L : R.Lift U) (γ : Path z z) (t : B ⊕ G)
    (h : R.traces γ Y.eo Y.ea t) : L.Computes γ := by
  rcases t with i | ((i | i) | i)
  · exact L.component γ h.1 h.2
  · exact self_row L γ (Y.eo i) h.1 h.2.1 h.2.2
  · let l : single T ⟶ K := singleMap (Y.ea i) ≫ Cell.plus.inr (single I.O) _ ≫
      Cell.plus.inl _ (single T)
    refine joining_row joined L γ (Y.ea i ≫ I.b) (Y.ea i ≫ I.k) (Y.ea i ≫ U.b)
      (by rw [Category.assoc, U.hb]) l ?_ ?_ ?_ h
    · have e : Y.ea i ≫ I.k ≫ I.t = 𝟙 _ :=
        (SFT.hom_base _).trans (SFT.hom_base _).symm
      have eq : singleMap (Y.ea i) ≫ singleMap I.k ≫ singleMap I.t = 𝟙 _ := by
        rw [← singleMap_comp, ← singleMap_comp, e, singleMap_id]
      simp only [l, U.signed, Category.assoc, Cell.plus.inl_desc, Cell.plus.inr_desc,
        Preadditive.comp_sub, singleMap_comp, reassoc_of% eq, Category.id_comp]
    · apply Cell.plus.hom_ext <;> simp [l, IncidenceSpread.map, Preadditive.comp_neg]
    · rw [Category.assoc, ← Category.assoc I.b, ← I.haC, Category.assoc I.attach,
        I.branch_π, Category.assoc (Y.ea i) I.k, ← Category.assoc I.k, ← I.haJ,
        Category.assoc I.attach, I.branch_π]
  · refine joining_row joined L γ I.Q I.jQ U.Q U.hQ
      (Cell.plus.inr ((single I.O).plus (single I.A)) (single T)) ?_ ?_ ?_ h
    · rw [U.signed, Cell.plus.inr_desc]
    · rw [IncidenceSpread.map, Cell.plus.inl_desc, Cell.plus.inr_desc]
    · rw [← Category.assoc I.Q, ← I.hQC, Category.assoc, I.branch_π,
        ← Category.assoc I.jQ, ← I.hQJ, Category.assoc, I.branch_π]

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
  obtain ⟨i, e, read⟩ := labelled_lift joined L (paths.γ t) t (paths.traces t)
  exact ⟨i, e, fun l => (paths.read t l).trans (read _ _ (paths.agrees l))⟩

end IncidenceSpread

end SectionConjecture.LogBound.PlaneAnchor.Relative
