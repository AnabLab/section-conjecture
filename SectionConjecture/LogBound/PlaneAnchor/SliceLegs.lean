import SectionConjecture.LogBound.PlaneAnchor.CutProduct
import SectionConjecture.LogBound.PlaneAnchor.GraphReturns
import SectionConjecture.LogBound.PlaneAnchor.JointCylinders

/-!
# The same prescribed returns in every slice

The product fixes both angular labels of each neck. Recover the labels of
the endpoints of the given arcs on one fibre and place those same arcs on
the other fibre. In particular a family of returns with all four angles
equal to one can be fixed before choosing the smooth parameter.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open scoped unitInterval

namespace Smoothing.Necks

/-- The component arc and, for a joining edge, the line arc, before
placement. Their domains can be the smaller affine exteriors. -/
def ReturnLegs.exteriorArcs {E O Y OC OJ : Type} [TopologicalSpace (Option E)]
    [TopologicalSpace O] [TopologicalSpace Y] [TopologicalSpace OC] [TopologicalSpace OJ]
    {near : C(O, Y)} {neck : C(Option E × I × Circle, Y)}
    {c : C(OC, O)} {j : C(OJ, O)} {join : E → Prop} {e : E} {α β γ δ : Circle}
    (L : ReturnLegs near neck c j join e α β γ δ) : C(I, OC) × Option (C(I, OJ)) :=
  match L with
  | .self _ p => (p.arc, none)
  | .joining _ p q => (p.arc, some q.arc)

end Smoothing.Necks

namespace Node.Chart.Cuts.Product.Slice

open Smoothing.Necks

variable {S G E X O Y Y' : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace (Option E)]
    [DiscreteTopology (Option E)] [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace Y] [TopologicalSpace Y']
    {F : Pencil S G} {A : Option E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ}
    {u v : Option E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)}
    {H : Cuts F A U K r u v} {P : H.Product π j V O}
    {a b : ↥V} {i : C(Y, X)} {i' : C(Y', X)}
    (D : P.Slice a i) (D' : P.Slice b i')
    {f f' : Option E → C(I × Circle, ℂ × ℂ)}
    (m : ∀ e, (A e).Cylinder F a.val (u e) (v e) (f e))
    (m' : ∀ e, (A e).Cylinder F b.val (u e) (v e) (f' e))

/-- An exterior point meets a specified end of the placed cylinder in
one fibre exactly when it meets that end in the other fibre. -/
theorem same_ends (e : Option E) (z : Circle) (o : O) :
    (D.old o = Smoothing.Necks.collar (assemble fun d => (m d).place D.affine) e (0, z) ↔
      D'.old o = Smoothing.Necks.collar (assemble fun d => (m' d).place D'.affine) e (0, z)) ∧
    (D.old o = Smoothing.Necks.collar (assemble fun d => (m d).place D.affine) e (1, z) ↔
      D'.old o = Smoothing.Necks.collar (assemble fun d => (m' d).place D'.affine) e (1, z)) := by
  simp only [collar_assemble]
  rw [← (D.ends (m e) z).1, ← (D'.ends (m' e) z).1,
    ← (D.ends (m e) z).2, ← (D'.ends (m' e) z).2]
  constructor <;> exact ⟨fun h => congrArg D'.old (D.old_inj h),
    fun h => congrArg D.old (D'.old_inj h)⟩

variable {OC OJ : Type} [TopologicalSpace OC] [TopologicalSpace OJ]
    {c : C(OC, O)} {l : C(OJ, O)} {join : E → Prop} {d : E} {α β γ δ : Circle}
    (L : ReturnLegs D.old (assemble fun e => (m e).place D.affine) c l join d α β γ δ)

/-- For a joining edge the first arc ends at the upper end of the tree,
and the second arc starts at its lower end, ready for the reverse crossing. -/
def transportLegs :
    ReturnLegs D'.old (assemble fun e => (m' e).place D'.affine) c l join d α β γ δ :=
  match L with
  | .self h p =>
    .self h ⟨p.arc,
      (D.same_ends D' m m' (some d) β (c (p.arc 0))).2.mp p.start,
      (D.same_ends D' m m' (some d) α (c (p.arc 1))).1.mp p.stop⟩
  | .joining h p q =>
    .joining h
      ⟨p.arc, (D.same_ends D' m m' (some d) β (c (p.arc 0))).2.mp p.start,
        (D.same_ends D' m m' none δ (c (p.arc 1))).2.mp p.stop⟩
      ⟨q.arc, (D.same_ends D' m m' none γ (l (q.arc 0))).1.mp q.start,
        (D.same_ends D' m m' (some d) α (l (q.arc 1))).1.mp q.stop⟩

/-- Every subdivision of either reference arc still uses the same maps. -/
@[simp] theorem transportLegs_arcs :
    (D.transportLegs D' m m' L).exteriorArcs = L.exteriorArcs := by
  cases L <;> rfl

/-- Returning to the marked fibre recovers the given legs themselves. -/
@[simp] theorem transportLegs_back :
    D'.transportLegs D m' m (D.transportLegs D' m m' L) = L := by
  cases L <;> rfl

end Node.Chart.Cuts.Product.Slice
end SectionConjecture.LogBound.PlaneAnchor
