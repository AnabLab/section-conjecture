import SectionConjecture.LogBound.PlaneAnchor.SeamGraphLegs
import SectionConjecture.LogBound.PlaneAnchor.MovedLoops

/-!
# Exterior tests before choosing paths to the new base point

Use the original arcs in the normalization for the closed component
rows and for both sorts of graph legs. All tests are on individual
arcs, with the endpoint comparisons made in the smooth fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.CycleBlocks

open AlgebraicGeometry Smoothing.Necks
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {w : X → ℂ} {x₀ : Z} {G B : Type} {join : G → Prop}
    {S T T₀ O OC OJ : Type} [TopologicalSpace S] [TopologicalSpace T]
    [TopologicalSpace T₀] [TopologicalSpace (Option G)] [TopologicalSpace O]
    [TopologicalSpace OC] [TopologicalSpace OJ]
    {near : C(O, T)} {neck : C(Option G × I × Circle, T)}
    {near₀ : C(O, T₀)} {neck₀ : C(Option G × I × Circle, T₀)}
    {c : C(OC, O)} {j : C(OJ, O)} {t : I} {o : T} {o₀ : T₀}
    {Y : SchFT ℂ} {U V P Q : Γ(Y.X, ⊤)} {M : G ⊕ B ⊕ G → Γ(Y.X, ⊤)}
    {y : X} {τ : ℂ}

/-- The component field uses a closed replacement. The two open leg
fields have the endpoint quantifiers of Product.seam_legs. -/
structure ExteriorRows (A : CycleBlocks B join x w x₀)
    (L₀ : Loops B near₀ neck₀ t c j join o₀)
    (y : X) (τ : ℂ) (U V P Q : Γ(Y.X, ⊤)) (M : G ⊕ B ⊕ G → Γ(Y.X, ⊤))
    (k : C(S, Y.pt (Sp.pt (RingHom.id ℂ)))) (f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T))
    (near : C(O, T)) : Prop where
  component : ∀ i {s : T} (l : Path s s), (∀ u, near (c (L₀.arc i u)) = l u) →
    Clock.RealizesRow (Y := Y) U V P Q M f ((A.component i).forms y τ) (fun h => pathEval l h)
  curve : ∀ i (a b : S) {s t : T} (l : Path s t), s = f (k a) → t = f (k b) →
    (∀ u, near (c ((L₀.legs i).exteriorArcs.1 u)) = l u) →
      Nonempty ((A.curve i).Leg (Y := Y) y τ U V P Q M f (k a) (k b) l)
  line : ∀ i (h : join i) (δ : C(I, OJ)), (L₀.legs i).exteriorArcs.2 = some δ →
    ∀ (a b : S) {s t : T} (l : Path s t), s = f (k a) → t = f (k b) →
      (∀ u, near (j (δ u)) = l u) →
        Nonempty ((A.line i h).Leg (Y := Y) y τ U V P Q M f (k a) (k b) l)

variable {A : CycleBlocks B join x w x₀} {L₀ : Loops B near₀ neck₀ t c j join o₀}
    {L : Loops B near neck t c j join o}
    {k : C(S, Y.pt (Sp.pt (RingHom.id ℂ)))} {f : C(Y.pt (Sp.pt (RingHom.id ℂ)), T)}
    (H : A.ExteriorRows (Y := Y) L₀ y τ U V P Q M k f near) (same : L₀.Same L)

include H same

/-- The component test holds on the actual transported loop. -/
theorem ExteriorRows.components (i : B) :
    Clock.RealizesRow (Y := Y) U V P Q M f ((A.component i).forms y τ)
      (fun h => pathEval (L.component i) h) :=
  H.component i _ fun u => congrArg (near ∘ c) (same.component i u)

/-- The collar endpoints need only be identified at angle one. -/
theorem ExteriorRows.graphs (hz : ∀ e u, L.z e u = 1)
    (cut : Option G → I → S) (placed : ∀ e r, f (k (cut e r)) = neck (e, r, 1)) (i : G) :
    Nonempty (A.GraphLegs (Y := Y) y τ U V P Q M f
      (k (cut (some i) 0)) (k (cut (some i) 1)) (k (cut none 0)) (k (cut none 1)) (L.legs i)) :=
  A.graphLegs_of_seams (L₀.legs i) (L.legs i) (hz _ _) (hz _ _) (hz _ _) (hz _ _)
    (same.returns i) k f cut placed (H.curve i _) (fun h δ e => H.line i h δ e _ _)

end SectionConjecture.LogBound.PlaneAnchor.CycleBlocks
