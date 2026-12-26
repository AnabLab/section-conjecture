import SectionConjecture.LogBound.PlaneAnchor.AdaptedLoops
import SectionConjecture.LogBound.PlaneAnchor.TwoComponents
import SectionConjecture.LogBound.PlaneAnchor.IntersectionBasis

/-!
# A primitive basis on the smoothing

The dimension estimate uses only the central fibre, the two traces and
excision. No reading is inferred from duality until the integral matrix
of the chosen loops has been constructed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops

open AlgebraicGeometry Module OAI.NumberTheory.Transcendence Betti Analytic
open scoped unitInterval

variable {G B X D O OC OJ : Type} [TopologicalSpace (Option G)] [DiscreteTopology (Option G)]
    [Fintype G] [DecidableEq G] [Fintype B] [DecidableEq B] [TopologicalSpace X]
    [TopologicalSpace D] [TopologicalSpace O] [CompactSpace O]
    [TopologicalSpace OC] [TopologicalSpace OJ]
    {old : C(O, X)} {cone : C(Option G × I × Circle, X)} {node : C(Option G, X)}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} [DecidablePred join]
    {k : C(D, X)}

omit [DecidableEq G] [Fintype B] [CompactSpace O] [DecidablePred join] in
/-- Take the actual identity block from integral classes on the normalized
component. Pulling them back along the collapse also kills every waist. -/
theorem component_tests {Y : Type} [TopologicalSpace Y] {x : Y}
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}
    (L : Loops B near neck t c j join x) (P : Pinch old near cone neck node t)
    (m : Normalization node k)
    (ι : C(OC, D)) (hι : ∀ r, old (c r) = k (ι r))
    (α : B → cohom ℤ D 1)
    (hα : ∀ b l, (1 : Matrix B B ℤ) b l = loopValue ((L.arc b).map ι.continuous) (α l)) :
    ∃ d : B → cohom ℤ Y 1,
      (∀ i b, character x (d b) (loopClass (L.based (.inl i))) = 0) ∧
      ∀ b l, (1 : Matrix B B ℤ) b l =
        character x (d l) (loopClass (L.based (.inr (.inl b)))) := by
  choose v hv using fun b => m.lift_component (α b)
  refine ⟨fun b => (pull ℤ P.f).H 1 (v b), ?_, ?_⟩
  · intro i b
    exact (collapsed_character P.f (L.aw i) (L.waist (some i))
      (Path.refl (node (some i))) (fun r => P.centre _ _) (v b)).trans (loopValue_refl _ _)
  · intro b l
    let p := (L.arc b).map ι.continuous
    have h := collapsed_character P.f (L.ac b) (L.component b) (p.map k.continuous)
      (fun r => (P.outside _).trans (hι (L.arc b r))) (v l)
    rw [← loopValue_pull k p (v l), (hv l).1] at h
    exact (hα b l).trans h.symm

/-- The chosen based loops have a dual basis and integral coordinates
for every other loop. The bound on the central fibre can be supplied
by `central_rank` before constructing a basis on either fibre. -/
theorem primitive [TracePurity] [Cell.HBFinite] {S : Scheme.{0}} (Y : SFT S) (s : S.pt ℂ)
    [PathConnectedSpace (Y.pt s)] [T2Space (Y.pt s)]
    [FiniteDimensional ℚ (cohom ℚ X 1)]
    {near : C(O, Y.pt s)} {neck : C(Option G × I × Circle, Y.pt s)} {x : Y.pt s}
    (L : Loops B near neck t c j join x)
    (h : CollarInputs old near cone neck node t) (P : Pinch old near cone neck node t)
    (m : Normalization node k)
    (hx : finrank ℚ (cohom ℚ X 1) ≤ Fintype.card G + Fintype.card B)
    (hy : finrank ℚ (cohom ℚ (Y.pt s) 2) = 1)
    (ι : C(OC, D)) (hι : ∀ r, old (c r) = k (ι r))
    (α : B → cohom ℤ D 1)
    (hα : ∀ b l, (1 : Matrix B B ℤ) b l = loopValue ((L.arc b).map ι.continuous) (α l))
    (rel : L.Relation) :
    ∃ d : Basis (G ⊕ B ⊕ G) ℚ ((Cell.single Y).HB s ℚ 1),
      (∀ i l, loopValue (L.based i) (Cell.singleB s ℚ 1 Y (d l)) = if l = i then 1 else 0) ∧
      ∀ q : Path x x, ∃ a : (G ⊕ B ⊕ G) → ℤ, ∀ v : cohom ℚ (Y.pt s) 1,
        loopValue q v = ∑ i, (a i : ℚ) * loopValue (L.based i) v := by
  obtain ⟨hr, hw⟩ := P.readings m.post_injective m.top_rank hy
    (fun e => positiveTurn (L.d e)) (fun _ _ => rfl) (fun i => if join i then 1 else 0) rel
  have bound := smooth_rank Y s (G := G) (B := B) (P.exactness ℚ).2 hx hr
    (waistEquiv (Option G)) Fintype.card_option
  obtain ⟨d, zero, mid⟩ := L.component_tests P m ι hι α hα
  obtain ⟨T⟩ := h.tests
  obtain ⟨χ, M, hm, h₁, h₂, h₃, h₄, h₅⟩ :=
    intersections (near := near) (neck := neck) x t (neck.comp (middle t))
      (fun _ _ => rfl) (fun e => positiveTurn (L.d e)) L.aw L.component
      (fun b r => ⟨c (L.arc b r), rfl⟩) L.ac (fun i => crossing (L.z (some i)))
      (fun i => (L.legs i).back (crossing (L.z none)))
      (fun i => ((L.legs i).back_spec (crossing (L.z none))).1) L.ag
      hw d 1 isUnit_one zero mid (fun i => T (some i))
  exact Integral.basis_of_intersections Y s x bound L.based χ M hm h₁ h₂ h₃ h₄ h₅

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks.Loops
