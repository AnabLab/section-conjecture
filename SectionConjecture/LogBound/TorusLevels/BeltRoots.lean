import SectionConjecture.LogBound.TorusLevels.BeltIssue
import SectionConjecture.LogBound.TorusSamples.InstalledShutter

/-!
# The phased roots do not depend on the private angles

Read both ordinary arguments on the same torus as the emitted page.
The free angle in each of the two presentations may vary independently.
The root identities hold before raising the roots to the shutter power.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange.RoleSlots.BeltAxes

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open VolumeComparison Puiseux Arith MovingGates RowLaws PriceRows
open TorusSamples
open scoped Classical

variable {Δ : Type} [Fintype Δ] {o n r : ℕ} {a charge : ℝ}
    (q : BeltAxes Δ o n r a charge) (k s : ℝ) (x : UnitAddTorus (Fin o))

/-- The ramp in the ordinary chart is the shared ramp of the selected sample. -/
theorem common_ramp (z : UnitAddTorus (Fin n)) (j : ℕ) :
    meshRoot q.ord.common (q.dep.common k s)
      ((Angles.ofVars (o := o) (d := n) q.layout.common (q.wind ∘ shared) (q.shift ∘ shared)).tint
        (Fintype.equivFin _).symm (x, z)) ramp j =
    meshRoot q.ord.arc (q.dep.arc k s) (q.layout.phase q.wind q.shift x) (shared ramp) j := by
  apply Units.ext
  exact congrArg (fun c : Circle =>
    ((rad q.ord.common (q.dep.common k s) (ramp (Δ := Δ)) : ℂ) * (c : ℂ)) ^ j)
    (q.layout.phase_common q.wind q.shift x z (.inr (.inl true)))

/-- All ordinary slots on the arc use the same chosen argument. -/
theorem arc_ordinary (z : UnitAddTorus (Fin n)) (i : R₁ Δ) (j : ℕ) :
    meshRoot q.ord.arc (q.dep.arc k s)
      ((Angles.ofVars (o := o) (d := n) q.layout.arc q.wind q.shift).tint
        (Fintype.equivFin _).symm (x, z)) (ordinaryRole i) j =
    meshRoot q.ord.arc (q.dep.arc k s) (q.layout.phase q.wind q.shift x) (ordinaryRole i) j := by
  apply Units.ext
  exact congrArg (fun c : Circle =>
    ((rad q.ord.arc (q.dep.arc k s) (ordinaryRole i) : ℂ) * (c : ℂ)) ^ j)
    (q.layout.phase_arc q.wind q.shift x z i)

/-- Both evaluated ramps already agree at the actual root order, and
the time of the arc is read off before choosing the private angle. -/
theorem sample_roots (v w : UnitAddTorus (Fin n)) :
    let η := (Angles.ofVars (o := o) (d := n) q.layout.common
      (q.wind ∘ shared) (q.shift ∘ shared)).tint (Fintype.equivFin _).symm (x, v)
    let ξ := (Angles.ofVars (o := o) (d := n) q.layout.arc q.wind q.shift).tint
      (Fintype.equivFin _).symm (x, w)
    let root := meshRoot q.ord.arc (q.dep.arc k s) (q.layout.phase q.wind q.shift x)
    let j := q.ord.step r
    meshRoot q.ord.common (q.dep.common k s) η ramp j = root (shared ramp) j ∧
    meshRoot q.ord.arc (q.dep.arc k s) ξ (shared ramp) j = root (shared ramp) j ∧
    meshRoot q.ord.arc (q.dep.arc k s) ξ RoleSlots.time j = root RoleSlots.time j :=
  ⟨q.common_ramp k s x v _, q.arc_ordinary k s x w (.inr (.inr (.inl true))) _,
    q.arc_ordinary k s x w (.inl none) _⟩

end SectionConjecture.LogBound.PriceChange.RoleSlots.BeltAxes
