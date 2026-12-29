import SectionConjecture.LogBound.PlaneAnchor.MovedLoops

/-!
# Placing the same reference loops on another slice

Only the basing paths are chosen afresh. Use the two fixed exterior
labels at each end to place the old return arcs without moving them.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open scoped unitInterval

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

variable {OC OJ B : Type} [TopologicalSpace OC] [TopologicalSpace OJ]
    {c : C(OC, O)} {l : C(OJ, O)} {join : E → Prop} {t : I} {x : Y} {x' : Y'}
    (L : Loops B D.old (assemble fun e => (m e).place D.affine) t c l join x)
    (base : ∀ a, Path x' a)

/-- The angles, components and the two kinds of graph legs are chosen
before the new fibre and its base point. -/
def carry : Loops B D'.old (assemble fun e => (m' e).place D'.affine) t c l join x' where
  d := L.d
  y := L.y
  arc := L.arc
  z := L.z
  legs e := D.transportLegs D' m m' (L.legs e)
  aw _ := base _
  ac _ := base _
  ag _ := base _

theorem carry_same : L.Same (D.carry D' m m' L base) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun e => (D.transportLegs_arcs D' m m' (L.legs e)).symm⟩

end Node.Chart.Cuts.Product.Slice
end SectionConjecture.LogBound.PlaneAnchor
