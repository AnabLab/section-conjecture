import SectionConjecture.LogBound.PlaneAnchor.GraphLegs
import SectionConjecture.LogBound.PlaneAnchor.SliceLegs

/-!
# Reading the placed return arcs from their seam data

Apply the curve and line instances of Product.seam_legs on a single
fibre. The marked reference paths may have been placed on another fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.CycleBlocks

open AlgebraicGeometry Smoothing.Necks
open OAI.NumberTheory.Transcendence
open scoped unitInterval

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {x₀ : Z} {G B : Type} {join : G → Prop}
    {S T T₀ O OC OJ : Type} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace T₀] [TopologicalSpace (Option G)] [TopologicalSpace O]
    [TopologicalSpace OC] [TopologicalSpace OJ]
    {near : C(O, T)} {neck : C(Option G × I × Circle, T)}
    {near₀ : C(O, T₀)} {neck₀ : C(Option G × I × Circle, T₀)}
    {c : C(OC, O)} {j : C(OJ, O)} {i : G}
    {Y : SchFT ℂ} {U V P Q : Γ(Y.X, ⊤)} {M : G ⊕ B ⊕ G → Γ(Y.X, ⊤)}
    {y : X} {τ : ℂ} {a b d e a₀ b₀ d₀ e₀ : Circle}

/-- Use the angle-one cuts, with cut e r given by the lift at (r, 1).
For a joining edge the upper tree cut ends the curve leg and the lower
tree cut starts the line leg. -/
theorem graphLegs_of_seams (A : CycleBlocks B join x w x₀)
    (L₀ : ReturnLegs near₀ neck₀ c j join i a₀ b₀ d₀ e₀)
    (L : ReturnLegs near neck c j join i a b d e)
    (ha : a = 1) (hb : b = 1) (hd : d = 1) (he : e = 1)
    (same : L₀.exteriorArcs = L.exteriorArcs)
    (k : C(S, Y.pt (Sp.pt (RingHom.id ℂ)))) (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T))
    (cut : Option G → I → S) (placed : ∀ e r, f (k (cut e r)) = neck (e, r, 1))
    (curve : ∀ a : S,
      ∀ {s t : T} (l : Path s t), s = f (k (cut (some i) 1)) → t = f (k a) →
        (∀ u, near (c (L₀.exteriorArcs.1 u)) = l u) →
        Nonempty ((A.curve i).Leg (Y := Y) y τ U V P Q M f (k (cut (some i) 1)) (k a) l))
    (line : ∀ (h : join i) (δ : C(I, OJ)), L₀.exteriorArcs.2 = some δ →
      ∀ {s t : T} (l : Path s t), s = f (k (cut none 0)) → t = f (k (cut (some i) 0)) →
        (∀ u, near (j (δ u)) = l u) →
        Nonempty ((A.line i h).Leg (Y := Y) y τ U V P Q M f
          (k (cut none 0)) (k (cut (some i) 0)) l)) :
    Nonempty (A.GraphLegs (Y := Y) y τ U V P Q M f
      (k (cut (some i) 0)) (k (cut (some i) 1)) (k (cut none 0)) (k (cut none 1)) L) := by
  subst a b d e
  rw [same] at curve line
  cases L with
  | self _ p =>
    exact curve (cut (some i) 0) p.path (placed (some i) 1).symm (placed (some i) 0).symm
      (fun _ => rfl)
  | joining h p q =>
    obtain ⟨hc⟩ := curve (cut none 1) p.path (placed (some i) 1).symm
      (placed none 1).symm (fun _ => rfl)
    obtain ⟨hl⟩ := line h q.arc rfl q.path (placed none 0).symm (placed (some i) 0).symm
      (fun _ => rfl)
    simp only [GraphLegs]
    exact ⟨⟨hc, hl⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.CycleBlocks
