import SectionConjecture.LogBound.PlaneAnchor.CutGraph
import SectionConjecture.LogBound.PlaneAnchor.NormalizedLoops

/-!
# Choosing the adapted loops with prescribed returns

In trperiod, Lemma `lem:gen`, cutting a graph loop changes its base
point but retains its reading on all classes. Keep one collection of
chosen exterior legs both for the shift and for the period paths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti Necks
open scoped unitInterval

variable {G B D Y O OJ : Type} [TopologicalSpace (Option G)]
    [TopologicalSpace D] [TopologicalSpace Y] [TopologicalSpace O] [TopologicalSpace OJ]
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}
    {join : G → Prop} {W : Set D}
    {c : C(↥W, O)} {j : C(OJ, O)}

/-- Use the specified return legs for every graph loop and keep the
actual component representatives, even when there are none. -/
theorem ComponentBasis.with_cuts [DecidableEq B] [PathConnectedSpace Y]
    {S : Set D} (A : ComponentBasis B S)
    (hx : A.x ∈ W) (hw : ∀ i t, A.q i t ∈ W) (t : I) (x : Y)
    (lo : Path ((0 : I), (1 : Circle)) (t, 1))
    (hi : Path (t, (1 : Circle)) ((1 : I), 1))
    (h : (lo.trans hi).Homotopic (crossing (.const I 1)))
    (P : G → ∀ {y : Y}, Path y y → Prop)
    (chosen : ∀ i : G, ∃ l : ReturnLegs near neck c j join i 1 1 1 1,
      P i (l.cutGraph lo hi)) :
    ∃ (L : Loops B near neck t c j join x)
      (γ : ∀ i, Path (Necks.collar neck (some i) (t, 1)) (Necks.collar neck (some i) (t, 1))),
      L.d = (fun _ => 1) ∧ (∀ i r, (L.arc i r).val = A.q i r) ∧
      (∀ i (v : cohom ℚ Y 1), loopValue (γ i) v = loopValue (L.graph i) v) ∧
      ∀ i, P i (γ i) := by
  choose legs read using chosen
  let a : W := ⟨A.x, hx⟩
  let p (i : B) : Path a a :=
    ⟨⟨fun r => ⟨A.q i r, hw i r⟩, (A.q i).continuous.subtype_mk _⟩,
      Subtype.ext (A.q i).source, Subtype.ext (A.q i).target⟩
  let L : Loops B near neck t c j join x :=
    ⟨fun _ => 1, fun _ => a, p, fun _ => .const I 1, legs,
      fun _ => PathConnectedSpace.somePath _ _, fun _ => PathConnectedSpace.somePath _ _,
      fun _ => PathConnectedSpace.somePath _ _⟩
  exact ⟨L, fun i => (legs i).cutGraph lo hi, rfl, fun _ _ => rfl,
    fun i => (legs i).cutGraph_value lo hi h, read⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
