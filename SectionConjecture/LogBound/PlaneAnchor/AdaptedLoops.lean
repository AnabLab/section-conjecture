import SectionConjecture.LogBound.PlaneAnchor.PinchedFibre
import SectionConjecture.LogBound.PlaneAnchor.TurnSweep

/-!
# A common choice of adapted loops

The input paths on the normalization and all the arcs and angles on the
annuli are fixed before constructing the basis. The pinch, the transverse
tests and the turn use exactly these same paths. Basing is arbitrary.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {G B X Y O OC OJ : Type} [TopologicalSpace (Option G)] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]

/-- One positive angular turn, starting at a specified phase. -/
def positiveTurn (d : Circle) : Path d d :=
  ⟨⟨fun t => d * Circle.exp (2 * Real.pi * (t : ℝ)), by fun_prop⟩, by simp, by simp⟩

/-- Reference data for the three blocks. Component paths come from OC,
the exterior of the original normalized curve. The graph returns use arcs
on that piece and, at joining edges, also on the other piece OJ. -/
structure Loops (B : Type) (near : C(O, Y)) (neck : C(Option G × I × Circle, Y))
    (t : I) (c : C(OC, O)) (j : C(OJ, O)) (join : G → Prop) (x : Y) where
  d : Option G → Circle
  y : B → OC
  arc : ∀ b, Path (y b) (y b)
  z : Option G → C(I, Circle)
  legs : ∀ i : G, ReturnLegs near neck c j join i
    (z (some i) 0) (z (some i) 1) (z none 0) (z none 1)
  aw : ∀ i, Path x (collar neck (some i) (t, d (some i)))
  ac : ∀ b, Path x (near (c (y b)))
  ag : ∀ i, Path x (collar neck (some i) (0, z (some i) 0))

namespace Loops

variable {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {x : Y}
    (L : Loops B near neck t c j join x)

/-- The orientations and component cycles may be specified first. -/
theorem choose [PathConnectedSpace OC] [PathConnectedSpace OJ] [PathConnectedSpace Y]
    (h : Attachments near neck c j join) (t : I) (x : Y)
    (d : Option G → Circle) (y : B → OC) (arc : ∀ b, Path (y b) (y b))
    (z : Option G → C(I, Circle)) :
    ∃ L : Loops B near neck t c j join x,
      L.d = d ∧ L.z = z ∧ ∀ b r, L.arc b r = arc b r := by
  let leg := fun i => Classical.choice (h.returns i (z (some i) 0) (z (some i) 1)
    (z none 0) (z none 1))
  exact ⟨⟨d, y, arc, z, leg, fun _ => PathConnectedSpace.somePath _ _,
    fun _ => PathConnectedSpace.somePath _ _, fun _ => PathConnectedSpace.somePath _ _⟩,
    rfl, rfl, fun _ _ => rfl⟩

/-- Include the tree waist as well, before removing its redundant row. -/
def waist (e : Option G) := latitude neck e t (positiveTurn (L.d e))

/-- Place a reference loop in the smooth exterior. -/
def component (b : B) := (L.arc b).map (near.comp c).continuous

/-- Place the forward crossing and its chosen return. -/
def graph (i : G) := (L.legs i).graph (crossing (L.z (some i))) (crossing (L.z none))

/-- The original family of based loops, in block order. -/
def based : (G ⊕ B ⊕ G) → Path x x :=
  Sum.elim (fun i => ((L.aw i).trans (L.waist (some i))).trans (L.aw i).symm)
    (Sum.elim (fun b => ((L.ac b).trans (L.component b)).trans (L.ac b).symm)
      (fun i => ((L.ag i).trans (L.graph i)).trans (L.ag i).symm))

variable [Fintype G] [DecidablePred join]

/-- The tree waist is measured in the angle of the same circle as the pinch. -/
def Relation : Prop :=
  ∀ v : cohom ℚ Y 1, loopValue (L.waist none) v =
    -∑ i : G, ((if join i then 1 else 0 : ℤ) : ℚ) * loopValue (L.waist (some i)) v

omit [Fintype G] in
/-- The graph loop gains one waist, with the tree correction precisely
when the crossing joins the two components. -/
theorem graph_turn {V T : Type} [TopologicalSpace T] {π : T → V} {β : I → V} {f : Y → T}
    (D : Turn π β f near neck) (hi : Function.Injective near) (i : G) :
    ∃ q : Path (collar neck (some i) (0, L.z (some i) 0))
        (collar neck (some i) (0, L.z (some i) 0)),
      (∃ l, Sweeps π β f (L.graph i) q l l) ∧ ∀ v : cohom ℚ Y 1,
        loopValue q v = loopValue (L.graph i) v + loopValue (L.waist (some i)) v -
          ((if join i then 1 else 0 : ℤ) : ℚ) * loopValue (L.waist none) v := by
  obtain ⟨h, eq⟩ := D.graph hi i _ _ (L.legs i) t (neck.comp (middle t))
    (fun _ _ => rfl) (fun e => positiveTurn (L.d e)) (fun _ _ => rfl)
  refine ⟨_, h, fun v => ?_⟩
  rw [← smul_eq_mul, Int.cast_smul_eq_zsmul]
  exact eq ℚ v

end Loops
end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
