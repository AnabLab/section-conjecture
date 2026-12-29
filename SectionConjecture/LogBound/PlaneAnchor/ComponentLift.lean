import SectionConjecture.LogBound.PlaneAnchor.ReturnPull
import SectionConjecture.LogBound.PlaneAnchor.ClosedRowValue
import SectionConjecture.LogBound.PlaneAnchor.JoiningRestriction
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-!
# The component row on the chosen affine lift

For trperiod, Lemma `lem:gen`, the ends of a closed return agree on
the fibre. They need not come from a section on the whole spread.
Use zero on the labels and read the restriction on the ambient curve.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell SFT Betti
open SectionConjecture.LogBound.AbelianPanel.TwoMarks
open PeriodBounds MarkedSystems GeometricFamilies Geo


/-- A map of cones zero on the labels factors through the ambient object. -/
private theorem cone_zero_label {S T : Scheme.{0}} {A C : Cell (SFT S)} {B D : Cell (SFT T)}
    {u : S ⟶ T} {a : A ⟶ C} {b : B ⟶ D} {g : Along C D u}
    (e : (0 : Along A B u).Comm g a b) (h : a ≫ 𝟙 C = 0) :
    Along.cone a b 0 g e = (g.rcomp (inCone b)).lcomp (coneDesc a (𝟙 C) h) := by
  let f := Along.cone a b 0 g e
  have k : (0 : A ⟶ A) ≫ a = a ≫ 𝟙 C := by rw [h, Limits.zero_comp]
  have eq : f.lcomp (coneMap a a 0 (𝟙 C) k) = f := by
    dsimp only [f]
    rw [Along.cone_lcomp e k]
    apply Along.ext
    ext (i | i) (j | j) <;> simp
  have split : coneMap a a 0 (𝟙 C) k = coneDesc a (𝟙 C) h ≫ inCone a := by
    ext (i | i) (j | j) <;> simp [Cell.comp_f]
  rw [split, ← Along.lcomp_lcomp, (Along.comm_inCone a b 0 g e).eq] at eq
  exact eq.symm


private theorem pull_zero_label {S T : Scheme.{0}} {A C : Cell (SFT S)} {B D : Cell (SFT T)}
    {u : S ⟶ T} {a : A ⟶ C} {b : B ⟶ D} {g : Along C D u}
    (e : (0 : Along A B u).Comm g a b) (h : a ≫ 𝟙 C = 0)
    {s : S.pt ℂ} {t : T.pt ℂ} (hu : u.pt s = t) (v : (Cell.cone b).HB t ℚ 1) :
    (Along.cone _ _ _ _ e).pullB ℚ 1 hu v =
      pullB s ℚ 1 (coneDesc a (𝟙 C) h)
        (g.pullB ℚ 1 hu (pullB t ℚ 1 (inCone b) v)) := by
  rw [cone_zero_label e h, Along.pullB_lcomp, Along.pullB_rcomp]

variable {H : Hall} {I : IncidenceSpread H} {o a B : Type}
  [Fintype o] [Fintype a] [Fintype B]
  {Y : I.Face o a B} {s : H.Mark} {U : AffinePart Y} {R : I.Return s (Y.view s)}

local notation "T" => SFT.base (Sp H.A)
local notation "pt₀" => Sp.pt (RingHom.id ℂ)
local notation "seat₀" => H.seat (H.loc s)

/-- One choice of the label and the commuting square works for every
class in the full incidence comparison. -/
def Return.Lift.Computes (L : R.Lift U) {z : I.Z.pt seat₀} (γ : Path z z) : Prop :=
  ∃ (i : Along (single (SFT.base (Sp ℂ)))
      (((single I.O).plus (single I.A)).plus (single T)) (Sp.map (H.eval s)))
      (e : i.Comm (Along.singleCart L.c) (diff L.x) U.g),
    ∀ (a : (Cell.cone I.cone).HB seat₀ ℚ 1) (w : (single I.Z).HB seat₀ ℚ 1),
      I.SameClass s a w → loopValue γ (singleB seat₀ ℚ 1 I.Z w) =
        -reading (coneMap U.g I.cone (𝟙 _) (singleMap U.j) U.sq)
          (Along.cone _ _ _ _ e) L.p ℚ a

private theorem coincident_marks {X : SchFT ℂ}
    (x : Option Unit → (SFT.base (Sp ℂ) ⟶ X)) (p : Route x pt₀)
    (h : p.symm 0 = p.symm 1) : ∀ i, x i = x none := by
  have ends : (markMap x).an pt₀ (markPt pt₀ (Option Unit) (some ())) =
      (markMap x).an pt₀ (markPt pt₀ (Option Unit) none) :=
    p.symm.source.symm.trans (h.trans p.symm.target)
  rw [SFT.Hom.an_apply, SFT.Hom.an_apply, SFT.markMap_pt, SFT.markMap_pt] at ends
  rintro (_ | ⟨⟩)
  · rfl
  · apply X.sectionEquiv.symm.injective
    rw [sectionEquiv_symm, sectionEquiv_symm]
    exact ends


set_option maxHeartbeats 400000 in
private theorem component_closed (L : R.Lift U) {z : I.Z.pt seat₀} (γ : Path z z)
    (ends : L.p.symm 0 = L.p.symm 1)
    (proj : ∀ t, γ t = R.atZ t)
    (hz : diff L.x ≫ 𝟙 (single L.X) = 0) (w : (single I.Z).HB seat₀ ℚ 1) :
    loopValue γ (singleB seat₀ ℚ 1 I.Z w) =
      -read L.x pt₀ ℚ L.p (pullB pt₀ ℚ 1 (coneDesc (diff L.x) (𝟙 _) hz)
        ((Along.singleCart L.c).pullB ℚ 1 R.seat_eq
          (pullB seat₀ ℚ 1 (singleMap U.j) (pullB seat₀ ℚ 1 (singleMap (I.c ≫ I.π)) w)))) := by
  have hx := coincident_marks L.x L.p ends
  let b := (Along.singleCart L.c).pullB ℚ 1 R.seat_eq
    (pullB seat₀ ℚ 1 (singleMap U.j) (pullB seat₀ ℚ 1 (singleMap (I.c ≫ I.π)) w))
  let δ := L.p.symm.cast rfl (L.p.symm.source.symm.trans (ends.trans L.p.symm.target))
  have key : loopValue γ (singleB seat₀ ℚ 1 I.Z w) =
      loopValue δ (singleB pt₀ ℚ 1 L.X b) := by
    dsimp only [b]
    rw [Along.singleB_pullB_cart, singleB_pullB, singleB_pullB, pullH_apply, pullH_apply,
      pullH_apply, loopValue_pull, loopValue_pull, loopValue_pull]
    have eq (t : unitInterval) : γ t =
        ((δ.map (L.c.an R.seat_eq).continuous).map (U.j.an seat₀).continuous).map
          ((I.c ≫ I.π).an seat₀).continuous t := by
      rw [proj, Return.atZ, ← L.liesOver t, L.path t]
      rfl
    exact congrFun (congrArg DFunLike.coe (loopValue_congr eq)) _
  have zero : diff L.x ≫ singleMap (𝟙 L.X) = 0 := by rw [singleMap_id]; exact hz
  have closed := closed_row_value L.x (𝟙 L.X) (L.x none)
    (fun i => (Category.comp_id _).trans (hx i)) zero pt₀ L.p δ
    (fun t => by rw [SFT.id_an]; rfl) ℚ b
  have eq : coneDesc (diff L.x) (singleMap (𝟙 L.X)) zero =
      coneDesc (diff L.x) (𝟙 (single L.X)) hz := by
    have aux (g : single L.X ⟶ single L.X) (z : diff L.x ≫ g = 0)
        (hg : g = 𝟙 _) : coneDesc (diff L.x) g z = coneDesc (diff L.x) (𝟙 _) hz := by
      subst g
      rfl
    exact aux _ zero (singleMap_id L.X)
  rw [eq] at closed
  exact key.trans closed

set_option maxHeartbeats 400000 in
/-- A component loop has no label part. Pull the absolute class back to
the actual fibre of the affine open and use the coincident ordered ends. -/
theorem Return.Lift.component (L : R.Lift U) {z : I.Z.pt seat₀} (γ : Path z z)
    (cl : R.atCurve 0 = R.atCurve 1) (proj : ∀ t, γ t = R.atZ t) :
    L.Computes γ := by
  have : IsOpenImmersion U.j.hom := U.opn
  have ends : L.p.symm 0 = L.p.symm 1 := by
    rw [← L.path, ← L.path]
    apply (L.c.ptEquiv' R.seat_eq).injective
    apply (U.j.isOpenEmbedding_pt seat₀).injective
    exact (L.liesOver 0).trans (cl.trans (L.liesOver 1).symm)
  have hx := coincident_marks L.x L.p ends
  have hd : diff L.x = 0 := by
    change singleMap (L.x (some ())) - singleMap (L.x none) = 0
    rw [hx (some ()), sub_self]
  have hz : diff L.x ≫ 𝟙 (single L.X) = 0 := by rw [hd, Limits.zero_comp]
  have e : (0 : Along (single (SFT.base (Sp ℂ)))
        (((single I.O).plus (single I.A)).plus (single T)) (Sp.map (H.eval s))).Comm
        (Along.singleCart L.c) (diff L.x) U.g := by
    apply Along.comm_iff_hom.mpr
    rw [hd, Along.zero_hom, Limits.zero_comp, Limits.zero_comp]
  refine ⟨0, e, ?_⟩
  intro a w hw
  let f := coneMap U.g I.cone (𝟙 _) (singleMap U.j) U.sq
  have abs : pullB seat₀ ℚ 1 (inCone U.g) (pullB seat₀ ℚ 1 f a) =
      pullB seat₀ ℚ 1 (singleMap U.j) (pullB seat₀ ℚ 1 (singleMap (I.c ≫ I.π)) w) := by
    rw [← hw.on_component, ← Cell.pullS_comp_apply, ← Cell.pullS_comp_apply,
      show inCone U.g ≫ f = singleMap U.j ≫ inCone I.cone from inCone_coneMap ..]
  refine (component_closed L γ ends proj hz w).trans ?_
  symm
  change -read L.x pt₀ ℚ L.p ((Along.cone _ _ _ _ e).pullB ℚ 1 R.seat_eq
    (pullB seat₀ ℚ 1 f a)) = _
  rw [pull_zero_label e hz R.seat_eq, abs]

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread
