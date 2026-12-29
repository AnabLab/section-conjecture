import SectionConjecture.LogBound.PlaneAnchor.AdaptedCollapse
import SectionConjecture.LogBound.PlaneAnchor.SingleShift

/-!
# The signed turn in the marked basis

The basis at the second mark is put on the original singular fibre by
location equality. The sweep computes its coordinates, including the
negative return across the tree edge. The same incidence coefficients
appear in the relation among the waists.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {H : Hall} {V : SchFT H.A} {G B O OC OJ : Type} [TopologicalSpace (Option G)]
    [TopologicalSpace O] [TopologicalSpace OC] [TopologicalSpace OJ]
    [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B]
    (m : Marking H (G ⊕ B ⊕ G) (Cell.single V) 1)
    {s r : H.Mark} {x : V.pt (H.seat (H.loc s))}
    {near : C(O, V.pt (H.seat (H.loc s)))}
    {neck : C(Option G × I × Circle, V.pt (H.seat (H.loc s)))}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} [DecidablePred join]
    (L : Loops B near neck t c j join x)

/-- Change of marking by the computed matrix, with equality on the initial
singular fibre. This compares every class, without a comparison of periods. -/
theorem turn (a : Path s r) (e : H.loc s = H.loc r)
    (D : Turn V.π.pt (fun u => H.seat (H.loc (a u))) (fun y => y.val) near neck)
    (hi : Function.Injective near) (rel : L.Relation)
    (dual : ∀ i l, loopValue (L.based i) (Cell.singleB _ ℚ 1 V (m.b s l)) =
      if l = i then 1 else 0) :
    let b := (m.b s).map (Cell.singleB _ ℚ 1 V)
    let b' := singleBasisAt (H := H) (X := V) e (m.b r)
    ∀ i, b i = ∑ l, (1 + logRows B (incidence join)) l i • b' l := by
  intro b b'
  have hd : ∀ i l, loopValue (L.based i) (b l) = if l = i then 1 else 0 := dual
  have hread {y z : V.pt (H.seat (H.loc s))} (base : Path x y) (p : Path y y) (q : Path z z)
      (i : G ⊕ B ⊕ G) (h : L.based i = (base.trans p).trans base.symm)
      (sweep : ∃ l, Sweeps V.π.pt (fun u => H.seat (H.loc (a u)))
        (fun y : V.pt (H.seat (H.loc s)) => y.val) p q l l)
      (v : cohom ℚ (V.pt (H.seat (H.loc s))) 1) :
      b'.repr v i = loopValue q v := by
    obtain ⟨l, hl⟩ := sweep
    obtain ⟨w, rfl⟩ := (Cell.singleB (H.seat (H.loc s)) ℚ 1 V).surjective v
    rw [singleBasisAt_repr]
    exact swept_turn_repr_of_based m a e base p q hl (fun _ => rfl) i (by rw [← h]; exact dual i) w
  apply shift_of_crossings (incidence join) b b' (fun v => loopValue (L.waist none) v)
  · intro v
    rw [rel v]
    simp only [L.read_waist b hd, incidence]
  · intro v i
    obtain ⟨_, q, l, hs, hv⟩ := (D.cylinder (some i)).sweep_waist t
      (positiveTurn (L.d (some i))) (fun _ => rfl)
    exact (hread (L.aw i) _ q (.inl i) rfl ⟨l, hs⟩ v).trans
      ((hv ℚ v).trans (L.read_waist b hd i v))
  · intro v i
    have hs := D.component (L.component i) (c.comp (L.arc i).toContinuousMap) (fun _ => rfl) hi
    refine (hread (L.ac i) _ _ (.inr (.inl i)) rfl hs v).trans ?_
    rw [← L.read b hd]
    exact (DFunLike.congr_fun (loopValue_conj (L.ac i) (L.component i)) v).symm
  · intro v i
    obtain ⟨q, hs, hv⟩ := L.graph_turn D hi i
    refine (hread (L.ag i) _ q (.inr (.inr i)) rfl hs v).trans ((hv v).trans ?_)
    rw [L.read_waist b hd, ← L.read b hd (.inr (.inr i))]
    change _ = loopValue (((L.ag i).trans (L.graph i)).trans (L.ag i).symm) v + _ - _
    rw [loopValue_conj]
    rfl

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops
