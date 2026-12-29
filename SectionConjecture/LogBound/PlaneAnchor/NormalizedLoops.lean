import SectionConjecture.LogBound.PlaneAnchor.ComponentExterior
import SectionConjecture.LogBound.PlaneAnchor.AdaptedLoops
import SectionConjecture.LogBound.PlaneAnchor.TreeLink

/-!
# Use the two normalized components in the marked loops

Choose the dual component loops before fixing the size of the collars.
The closed exterior of the original component contains these loops. On
the other component the boundary orientations give the tree relation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti Analytic Necks
open scoped unitInterval

variable {G B D Y O : Type} [TopologicalSpace (Option G)]
    [TopologicalSpace D] [TopologicalSpace Y] [TopologicalSpace O]
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}
    {join : G → Prop} {W : Set D}

/-- Keep all the reference paths in the marked family. In particular
there is no need to choose new dual loops after the smoothing. -/
theorem ComponentBasis.realize [DecidableEq B] {S : Set D} (A : ComponentBasis B S)
    {OJ : Type} [TopologicalSpace OJ]
    [PathConnectedSpace W] [PathConnectedSpace OJ] [PathConnectedSpace Y]
    {c : C(↥W, O)} {j : C(OJ, O)}
    (h : Attachments near neck c j join) (hx : A.x ∈ W) (hw : ∀ i t, A.q i t ∈ W)
    (t : I) (x : Y) (d : Option G → Circle) (z : Option G → C(I, Circle)) :
    ∃ L : Loops B near neck t c j join x,
      L.d = d ∧ L.z = z ∧ (∀ i r, (L.arc i r).val = A.q i r) ∧
      ∀ i l, (1 : Matrix B B ℤ) i l =
        loopValue ((L.arc i).map continuous_subtype_val) (A.α l) := by
  let a : W := ⟨A.x, hx⟩
  let p (i : B) : Path a a :=
    ⟨⟨fun r => ⟨A.q i r, hw i r⟩, (A.q i).continuous.subtype_mk _⟩,
      Subtype.ext (A.q i).source, Subtype.ext (A.q i).target⟩
  obtain ⟨L, hd, hz, he⟩ := Loops.choose h t x d (fun _ => a) p z
  have eq (i r) : (L.arc i r).val = A.q i r := congrArg Subtype.val (he i r)
  refine ⟨L, hd, hz, eq, fun i l => ?_⟩
  rw [A.read, loopValue_congr (p := (L.arc i).map continuous_subtype_val) (q := A.q i) (eq i)]

namespace Necks.Loops

variable {J OC : Type} [TopologicalSpace J] [Plots J] [TopologicalSpace OC]
    {S V : Set J} {t : I} {c : C(OC, O)} {j : C(↥V, O)} {x : Y}
    [Fintype G] [DecidablePred join]

/-- Use the lower seam of exactly the joining collars, including the
distinguished tree collar. No disk on the line is needed for a self-node. -/
theorem relation_of_rims [Fintype S] [CompactSpace J] [TracePurity] [Purity]
    (L : Loops B near neck t c j join x)
    (hJ : BettiRegular J) (dim : PureDim J 1) (D : ∀ i : S, Tree.Disk i)
    (A : ∀ i, Tree.Rim (D i) V) (ho : IsClosed V)
    (cover : ∀ x : (Sᶜ : Set J), x.val ∈ V ∨ ∃ i, x ∈ (A i).patch)
    (apart : ∀ i j, i ≠ j → Disjoint (A i).patch (A j).patch)
    (label : Option {i // join i} ≃ S)
    (seam : ∀ k r, near (j ((A (label k)).boundary r)) =
      neck (k.map Subtype.val, 0, positiveTurn (L.d (k.map Subtype.val)) r)) :
    L.Relation := by
  intro v
  let w := neck.comp (middle t)
  have hw (e) : loopValue (L.waist e) v =
      loopValue (((positiveTurn (L.d e)).map (waistIn e).continuous).map w.continuous) v :=
    latitude_read t w (fun _ _ => rfl) e (positiveTurn (L.d e)) v
  simp only [hw]
  exact Tree.signed_relation hJ dim D A ho cover apart join label
    (near.comp j) neck t w (fun _ _ => rfl) (fun e => positiveTurn (L.d e)) seam v

end Necks.Loops
end SectionConjecture.LogBound.PlaneAnchor.Smoothing
