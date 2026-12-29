import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import SectionConjecture.LogBound.PlaneAnchor.PlanePointLift
import SectionConjecture.LogBound.PlaneAnchor.PlanePatchPoints
import SectionConjecture.LogBound.PlaneAnchor.PencilChart

/-!
# Lifting moving affine loops to the projective family

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. Lift the affine
coordinates and the moving base together. Over the punctured radius only
the projection to the plane needs to extend to zero. Over a turn, the
two fibre loops are identified pointwise by their plane coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open scoped unitInterval

/-- Use the chart with affine coordinates `(x,y)` and vector `[y,1,x]`. -/
def affineView : C(ℂ × ℂ, (PSpace (Fin 3)).pt ℂ) :=
  ⟨fun z => CP.proj (Fermat.planeVec z), Fermat.continuous_planePoint⟩

theorem affineView_rep (z : ℂ × ℂ) :
    PSpace.Rep (affineView z) ![z.2, 1, z.1] :=
  Fermat.affine_rep z

variable {d : ℕ} {T : Type} [TopologicalSpace T]

/-- An affine solution lifts continuously over its prescribed base.
The joint projections also identify any other lift at a single parameter. -/
theorem plane_track {R : Type} [CommRing R] (a : Terms d → R)
    {s : T → (Sp R).pt ℂ} {xy : T → ℂ × ℂ} (hs : Continuous s) (hc : Continuous xy)
    (eq : ∀ t, eval₂ (s t).toRingHom ![(xy t).1, (xy t).2] (affineEquation a) = 0) :
    ∃ g : C(T, (model a).X.pt ℂ), (∀ t, (model a).π.pt (g t) = s t) ∧
      (∀ t, (model a).j.pt (g t) = affineView (xy t)) ∧
      ∀ t y, (model a).π.pt y = s t →
        PSpace.Rep ((model a).j.pt y) ![(xy t).2, 1, (xy t).1] → g t = y := by
  have hit (t : T) : affineView (xy t) ∈ (model a).image (s t) := by
    apply (point_iff a (s t) (affineView_rep (xy t))).mpr
    exact (chart_eval a (s t).toRingHom ![(xy t).1, (xy t).2]).symm.trans (eq t)
  obtain ⟨g, base, proj, unique⟩ :=
    plane_point_lift (M := T) (model a) ⟨s, hs⟩ (affineView.comp ⟨xy, hc⟩) hit
  exact ⟨g, base, proj, fun t y hy hr =>
    unique t y hy ((affineView_rep (xy t)).unique hr).symm⟩

variable {H : Hall} (a : Terms d → H.A)

/-- A family of loops closes in the total space even when the initial
vertex moves. At a given mark one may use any matching fibre representative. -/
theorem marked_tracks {mark : T → H.Mark} {xy : T × I → ℂ × ℂ}
    (hm : Continuous mark) (hc : Continuous xy)
    (eq : ∀ t j, eval₂ (H.eval (mark t)) ![(xy (t,j)).1, (xy (t,j)).2]
      (affineEquation a) = 0)
    (close : ∀ t, xy (t,1) = xy (t,0)) :
    ∃ g : C(T × I, (model a).X.pt ℂ),
      (∀ t j, (model a).π.pt (g (t,j)) = H.seat (H.loc (mark t))) ∧
      (∀ t, g (t,1) = g (t,0)) ∧
      (∀ t j, affineView (xy (t,j)) = (model a).j.pt (g (t,j))) ∧
      ∀ t j u, mark t = u → ∀ y : (model a).sft.pt (Sp.pt (H.eval u)),
        PSpace.Rep ((model a).incl y) ![(xy (t,j)).2, 1, (xy (t,j)).1] → g (t,j) = y.val := by
  let s := fun q : T × I => H.seat (H.loc (mark q.1))
  have hs : Continuous s :=
    H.seat.continuous.comp (H.loc.continuous.comp (hm.comp continuous_fst))
  have he (q : T × I) :
      eval₂ (s q).toRingHom ![(xy q).1, (xy q).2] (affineEquation a) = 0 := by
    change eval₂ (Sp.pt (H.eval (mark q.1))).toRingHom ![(xy q).1, (xy q).2]
      (affineEquation a) = 0
    rw [Sp.toRingHom_pt]
    exact eq q.1 q.2
  obtain ⟨g, base, proj, unique⟩ := plane_track a hs hc he
  refine ⟨g, fun t j => base (t,j), ?_, fun t j => (proj (t,j)).symm, ?_⟩
  · intro t
    apply (model a).pt_ext
    · exact (base (t,1)).trans (base (t,0)).symm
    · rw [proj, proj, close]
  · intro t j u hu y hy
    subst u
    exact unique (t,j) y.val y.property hy

/-- A turn square with both end loops specified in the original fibres. -/
theorem turn_track {s t : H.Mark} (γ : Path s t) {xy : I × I → ℂ × ℂ}
    (hc : Continuous xy)
    (eq : ∀ i j, eval₂ (H.eval (γ i)) ![(xy (i,j)).1, (xy (i,j)).2]
      (affineEquation a) = 0)
    (close : ∀ i, xy (i,1) = xy (i,0))
    {x : (model a).sft.pt (Sp.pt (H.eval s))} (α : Path x x)
    {y : (model a).sft.pt (Sp.pt (H.eval t))} (β : Path y y)
    (start : ∀ j, PSpace.Rep ((model a).incl (α j)) ![(xy (0,j)).2, 1, (xy (0,j)).1])
    (finish : ∀ j, PSpace.Rep ((model a).incl (β j)) ![(xy (1,j)).2, 1, (xy (1,j)).1]) :
    ∃ g : C(I × I, (model a).X.pt ℂ),
      (∀ i j, (model a).π.pt (g (i,j)) = H.seat (H.loc (γ i))) ∧
      (∀ j, g (0,j) = (α j).val) ∧ (∀ j, g (1,j) = (β j).val) ∧
      ∀ i, g (i,1) = g (i,0) := by
  obtain ⟨g, base, closed, _, unique⟩ :=
    marked_tracks (H := H) a γ.continuous hc eq close
  exact ⟨g, base, fun j => unique 0 j s γ.source (α j) (start j),
    fun j => unique 1 j t γ.target (β j) (finish j), closed⟩

/-- A radial sweep on a shortened cut, with the projective limit at
zero. The final clause identifies the actual loop at each positive radius. -/
theorem radial_track (mark : I → H.Mark) (hm : ContinuousOn mark (Set.Ioi 0))
    {ε : I} (hε : 0 < ε) {xy : I × I → ℂ × ℂ} (hc : Continuous xy)
    (eq : ∀ t : I, 0 < t → ∀ j, eval₂ (H.eval (mark (ε * t)))
      ![(xy (t,j)).1, (xy (t,j)).2] (affineEquation a) = 0)
    (close : ∀ t, xy (t,1) = xy (t,0)) :
    ∃ (g : C(↥(Set.Ioi (0 : I)) × I, (model a).X.pt ℂ))
      (f : C(I × I, (PSpace (Fin 3)).pt ℂ)),
      (∀ t j, (model a).π.pt (g (t,j)) = H.seat (H.loc (mark (ε * t.val)))) ∧
      (∀ t, g (t,1) = g (t,0)) ∧
      (∀ (t : ↥(Set.Ioi (0 : I))) j, f (t.val,j) = (model a).j.pt (g (t,j))) ∧
      (∀ j, f (0,j) = affineView (xy (0,j))) ∧
      ∀ (t : ↥(Set.Ioi (0 : I))) j (y : (model a).sft.pt (Sp.pt (H.eval (mark (ε * t.val))))),
        PSpace.Rep ((model a).incl y) ![(xy (t.val,j)).2, 1, (xy (t.val,j)).1] →
          y.val = g (t,j) := by
  let u := fun t : ↥(Set.Ioi (0 : I)) => mark (ε * t.val)
  have hmul : Continuous fun t : ↥(Set.Ioi (0 : I)) => ε * t.val :=
    continuous_const.mul continuous_subtype_val
  have hu : Continuous u := hm.comp_continuous hmul (fun t => mul_pos hε t.property)
  let z := fun q : ↥(Set.Ioi (0 : I)) × I => xy (q.1.val,q.2)
  have hz : Continuous z :=
    hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨g, base, closed, proj, unique⟩ := marked_tracks (H := H) a hu hz
    (fun t => eq t.val t.property) (fun t => close t.val)
  exact ⟨g, affineView.comp ⟨xy, hc⟩, base, closed, proj, fun _ => rfl,
    fun t j y hy => (unique t j _ rfl y hy).symm⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
