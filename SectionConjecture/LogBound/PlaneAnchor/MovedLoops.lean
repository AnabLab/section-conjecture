import SectionConjecture.LogBound.PlaneAnchor.AlongSheets
import SectionConjecture.LogBound.PlaneAnchor.AdaptedLoops

/-!
# The same representative cycles on different fibres

Keep the angular paths, component arcs and exterior returns in the
reference domains. The basing paths in the two fibres are independent.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open scoped unitInterval

variable {V B X Y Y' O G OC OJ : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace O]
    [TopologicalSpace OC] [TopologicalSpace OJ] [TopologicalSpace (Option G)]
    {π : X → V} {β : I → V} {f : C(Y, X)} {g : C(Y', X)}
    {near : C(O, Y)} {near' : C(O, Y')}
    {neck : C(Option G × I × Circle, Y)} {neck' : C(Option G × I × Circle, Y')}
    {t : I} {c : C(OC, O)} {j : C(OJ, O)} {join : G → Prop} {x : Y} {x' : Y'}
    (L : Loops B near neck t c j join x) (L' : Loops B near' neck' t c j join x')

/-- Equality in the reference coordinates, before placing the loops. -/
structure Loops.Same : Prop where
  phase : L.d = L'.d
  angle : L.z = L'.z
  component : ∀ i u, L.arc i u = L'.arc i u
  returns : ∀ i, (L.legs i).exteriorArcs = (L'.legs i).exteriorArcs

namespace Motion

variable (M : Motion π β f g near near' neck neck')

include M in
private theorem sameGraph {i : G} {z a z' a' : C(I, Circle)}
    (D : ReturnLegs near neck c j join i (z 0) (z 1) (a 0) (a 1))
    (D' : ReturnLegs near' neck' c j join i (z' 0) (z' 1) (a' 0) (a' 1))
    (hz : z = z') (ha : a = a') (he : D.exteriorArcs = D'.exteriorArcs) :
    ∃ l, Sweeps π β id ((D.graph (crossing z) (crossing a)).map f.continuous)
      ((D'.graph (crossing z') (crossing a')).map g.continuous) l l := by
  subst z' a'
  exact ⟨_, M.graph D D' he (crossing z) (crossing a)⟩

variable {L L'} (same : L.Same L')
include M same

/-- Sweep a waist, including the omitted tree waist. -/
theorem waists (e : Option G) :
    ∃ l, Sweeps π β id ((L.waist e).map f.continuous) ((L'.waist e).map g.continuous) l l := by
  unfold Loops.waist
  rw [same.phase]
  exact ⟨_, M.along e ((Path.refl t).prod (positiveTurn (L'.d e)))⟩

/-- Sweep a component loop inside the exterior. -/
theorem components (i : B) :
    ∃ l, Sweeps π β id ((L.component i).map f.continuous)
      ((L'.component i).map g.continuous) l l := by
  refine ⟨fun r => M.exterior (r, c (L.y i)),
    ⟨fun u => M.exterior (u.1, c (L.arc i u.2)), by fun_prop⟩,
    fun _ _ => M.base _ _, fun _ => M.old _, ?_, ?_, ?_⟩
  · intro u
    change M.exterior (1, c (L.arc i u)) = _
    rw [same.component]
    exact M.old' _
  · intro r
    exact congrArg (fun o => M.exterior (r, c o)) (L.arc i).source
  · intro r
    exact congrArg (fun o => M.exterior (r, c o)) (L.arc i).target

/-- Sweep the graph loop with the original choice of exterior returns. -/
theorem graphs (i : G) :
    ∃ l, Sweeps π β id ((L.graph i).map f.continuous) ((L'.graph i).map g.continuous) l l :=
  M.sameGraph (L.legs i) (L'.legs i) (congrFun same.angle _) (congrFun same.angle _)
    (same.returns i)

end Motion
end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
