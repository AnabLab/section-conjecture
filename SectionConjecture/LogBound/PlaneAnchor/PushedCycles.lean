import SectionConjecture.LogBound.PlaneAnchor.PushedPaths
import SectionConjecture.LogBound.PlaneAnchor.AdaptedCollapse

/-!
# Readings of the adapted loops after the pinch

Read the original based loops on the central fibre. The waist block
vanishes for every coefficient group. The two retained blocks read
the same integral columns after every change of coefficients.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open Module OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {G B X Y O OC OJ A : Type} [TopologicalSpace (Option G)] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    [AddCommGroup A]
    {old : C(O, X)} {cone : C(Option G × I × Circle, X)} {node : C(Option G, X)}
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {x : Y}

/-- For any representative of the class, the joining term is the
original curve arc, minus the forward tree crossing, plus the line arc. -/
theorem ReturnLegs.graph_formula {i : G} {u v a b : Circle}
    (D : ReturnLegs old cone c j join i u v a b)
    (p : Path ((0 : I), u) ((1 : I), v)) (r : Path ((0 : I), a) ((1 : I), b))
    {w : (cochain A X).E 1} (hw : (cochain A X).Cycle w) :
    loopValue (D.graph p r) ((cochain A X).cl w) =
      pathEval (p.map (collar cone (some i)).continuous) w +
        (match D with
        | .self _ l => pathEval l.path w
        | .joining _ l k =>
          pathEval l.path w - pathEval (r.map (collar cone none).continuous) w +
            pathEval k.path w) := by
  cases D <;>
    simp only [ReturnLegs.graph, ReturnLegs.back, loopValue_cl _ hw, pathEval_trans hw,
      pathEval_symm hw, sub_eq_add_neg]

namespace Loops

variable (L : Loops B near neck t c j join x) (P : Pinch old near cone neck node t)

/-- All the collars, including the tree collar, are collapsed at the waist. -/
theorem pushed_latitude (e : Option G) (v : cohom A X 1) :
    loopValue ((L.waist e).map P.f.continuous) v = 0 := by
  have h : ∀ r, P.f (L.waist e r) = Path.refl (node e) r :=
    fun r => P.centre e (positiveTurn (L.d e) r)
  rw [loopValue_congr (A := A) (p := (L.waist e).map P.f.continuous) (q := Path.refl (node e)) h,
    loopValue_refl]

/-- Conjugation removes the arbitrary basing paths. -/
theorem pushed_waist (i : G) (v : cohom A X 1) :
    loopValue ((L.based (.inl i)).map P.f.continuous) v = 0 := by
  rw [← loopValue_pull P.f]
  change loopValue (((L.aw i).trans (L.waist (some i))).trans (L.aw i).symm)
    ((pull A P.f).H 1 v) = 0
  rw [loopValue_conj, loopValue_pull, L.pushed_latitude P]

/-- The component reading is taken along the original exterior arc. -/
theorem pushed_component (b : B) (v : cohom A X 1) :
    loopValue ((L.based (.inr (.inl b))).map P.f.continuous) v =
      loopValue ((L.arc b).map (old.comp c).continuous) v := by
  rw [L.map_based P]
  exact DFunLike.congr_fun (loopValue_conj ((L.pushed P).ac b) ((L.pushed P).component b)) v

/-- The graph reading is taken on the same exterior arcs and the cone
crossings. Apply graph_formula to expand any chosen cocycle representative. -/
theorem pushed_graph (i : G) (v : cohom A X 1) :
    loopValue ((L.based (.inr (.inr i))).map P.f.continuous) v =
      loopValue (((L.legs i).onCone P).graph
        (crossing (L.z (some i))) (crossing (L.z none))) v := by
  rw [L.map_based P]
  exact DFunLike.congr_fun (loopValue_conj ((L.pushed P).ag i) ((L.pushed P).graph i)) v

/-- The endpoint restriction identity of a radial probe compares the
same paths on both fibres, including their original basing paths. -/
theorem probe_read {u : cohom A Y 1} {v : cohom A X 1}
    (h : u = (pull A P.f).H 1 v) (i : G ⊕ B ⊕ G) :
    loopValue (L.based i) u = loopValue ((L.pushed P).based i) v := by
  rw [h, loopValue_pull, L.map_based P]

variable [DecidableEq G] [DecidableEq B]
    {b : Basis (G ⊕ B ⊕ G) ℚ (cohom ℚ Y 1)} (R : Descent P.f b)

/-- These are the single integral columns supplied by descend at every level. -/
theorem pushed_read
    (hread : ∀ i l, loopValue (L.based i) (R.d l) = if l = i then 1 else 0)
    (i : G ⊕ B ⊕ G) (l : B ⊕ G) (φ : ℤ →+ A) :
    loopValue ((L.based i).map P.f.continuous) ((post X φ).H 1 (R.a l)) =
      φ (if Sum.inr l = i then 1 else 0) := by
  rw [← loopValue_pull P.f, R.change l A φ, loopValue_post, hread]

/-- Integral duality on the retained paths, in the form needed to
test equality on the central fibre modulo powers of two. -/
theorem pushed_integral
    (hread : ∀ i l, loopValue (L.based i) (R.d l) = if l = i then 1 else 0)
    (i l : B ⊕ G) :
    loopValue ((L.based (.inr i)).map P.f.continuous) (R.a l) = if l = i then 1 else 0 := by
  rw [← loopValue_pull P.f, R.integral, hread]
  simp

/-- The retained central basis has the same coordinate convention. -/
theorem pushed_dual
    (dual : ∀ i l, loopValue (L.based i) (b l) = if l = i then 1 else 0)
    (i l : B ⊕ G) :
    loopValue ((L.based (.inr i)).map P.f.continuous) (R.c l) = if l = i then 1 else 0 := by
  rw [← loopValue_pull P.f, R.rational, dual]
  simp

end Loops
end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
