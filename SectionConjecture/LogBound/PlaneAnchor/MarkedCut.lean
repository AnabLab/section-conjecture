import SectionConjecture.LogBound.PlaneAnchor.RayGeometry
import SectionConjecture.LogBound.PlaneAnchor.CutMarking

/-!
# The adapted marking in the actual smooth fibre

For trperiod, Lemma `lem:gen`, cut every graph loop at the chosen
node. The cuts preserve the classes of the graph loops. The component
loops retain their full projection to the original normalization.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Tangent
open Betti PlaneEquation Cell Smoothing Smoothing.Necks
open scoped unitInterval

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d} (r : W.Restriction J)
  {ι : Type} [Finite ι] {y : ι → J.A} {b : Terms d → J.A}
  {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} (L : PencilFamily y b q)
  {x : J.Pt} (D : RayCut r L x)
  [DecidableEq S.o] [DecidableEq S.a] {B : Type} [Fintype B] [DecidableEq B]

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "X" => r.I.Z.pt (J.seat x)
local notation "Y" =>
  SFT.pt (PSpace.Embedded.sft (model L.coeffsAt))
    (L.P.star.U.H.seat (L.P.star.U.H.loc (D.ray.lift 1)))
local notation "k" => SFT.Hom.an (r.I.c ≫ r.I.π) (J.seat x)
local notation "src" => r.I.C.pt (J.seat x)

set_option maxHeartbeats 400000 in
/-- Simultaneous choice of the shift, the descent and all the dual
rows. The rank and the projection use one component basis. -/
theorem RayCut.marked
    [TopologicalSpace (Option G)]
    {O OJ : Type} [TopologicalSpace O] [TopologicalSpace OJ]
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}
    {node : C(Option G, X)}
    {o : Y} {U : Set src} {t : I}
    {c : C(↥U, O)} {j : C(OJ, O)} {join : G → Prop} [DecidablePred join]
    (K : Loops B near neck t c j join o)
    (h : Loops.CutBasis (H := L.P.star.U.H) (V := (model L.coeffsAt).sft)
      (s := D.ray.lift 1) (r := D.last) («G» := G) (B := B) (D := src) («X» := X)
      (O := O) (OJ := OJ) (W := U) (near := near) (neck := neck) (c := c) (j := j)
      (join := join) (x := o) (t := t) K D.f D.closes)
    (reps : ∀ i, PSpace.Rep ((model W.a).incl ((W.m.hom.an _) (r.z.pt (node (some i)))))
      ![x (r.p.ψ (W.ν (.inl i) 0)), 1, x (r.p.ψ (W.ν (.inl i) 2))])
    (outside : ∀ u : U, D.f (near (c u)) = k u.val)
    (centre : ∀ i z, D.f (neck (i, t, z)) = node i)
    (A : ComponentBasis B (∅ : Set src))
    (rank : finrank ℚ ((single r.I.C).HB (J.seat x) ℚ 1) = Fintype.card B)
    (arc : ∀ (i : B) (v : I), (K.arc i v).val = A.q i v)
    (comp : ∀ i {z : X} (γ : Path z z), (∀ v, γ v = k (A.q i v)) →
      Projects (B := B) r x (.inl i) γ)
    (signs : Loops.incidence join = pencilSigns S)
    {z : G → Y} (γ : ∀ i, Path (z i) (z i))
    (same : ∀ i (v : cohom ℚ Y 1), loopValue (γ i) v = loopValue (K.graph i) v)
    (proj : ∀ i, Projects (B := B) r x (.inr i) ((γ i).map D.f.continuous)) :
    Nonempty (RayLoops r L B D) := by
  let base : Rows S B → Y :=
    Sum.elim (fun i => Smoothing.Necks.collar neck (some i) (t, K.d (some i)))
      (Sum.elim (fun i => near (c (K.y i))) z)
  let loops : ∀ i, Path (base i) (base i)
    | .inl i => K.waist (some i)
    | .inr (.inl i) => K.component i
    | .inr (.inr i) => γ i
  have onC (i : B) (v : I) : D.f (K.component i v) = k (A.q i v) := by
    rw [← arc]
    exact outside _
  refine ⟨h.m, ?_, ?_, base, loops, ?_, ?_, ?_, A, rank, onC⟩
  · have shift := h.shift
    rw [signs] at shift
    exact shift
  · exact h.descent
  · rintro (i|i|i) l
    · exact h.waist i l
    · exact h.component i l
    · exact (same i _).trans (h.graph i l)
  · intro i v
    have eq : D.f (loops (.inl i) v) = node (some i) := by
      exact centre _ _
    rw [eq]
    exact reps i
  · rintro (i|i)
    · exact comp i _ (onC i)
    · exact proj i

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source
