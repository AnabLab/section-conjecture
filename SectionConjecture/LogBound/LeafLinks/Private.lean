import SectionConjecture.LogBound.BoundaryCosts.SeedSampling
import SectionConjecture.LogBound.JointPlan.Catalogue
import SectionConjecture.LogBound.Planning.Reading
import SectionConjecture.LogBound.RowLaws.Angles

/-!
# The two private angles of an arithmetic row

Trsync 35–49 and trwindow 209–216. Both the starting angle and the
cusp argument come from private slots. Take their windings on the
common root cover before rotating the starting angle on the belt.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds
open HodgeBounds.FourierGates
open JointPlan BoundaryCosts BoundaryCosts.Physical

variable {o d m n : ℕ} {J : Type}

/-- A single cusp root from a row, restricted to its private slot. -/
def privateRoot (a : RowLaws.Angles o d m) (i : Fin m) (p : Fin d) : Roots d 1 where
  slot := ⟨fun _ => p, fun _ _ _ => Subsingleton.elim _ _⟩
  wind _ := a.wind i
  shift _ _ := a.shift i
  measurable := measurable_const

variable (a : RowLaws.Angles o d m) (e : Fin m ≃ J) (f : Bool → J)
    (p : Bool → Fin d) (v : Roots d n) (j : Fin n) (θ : Circle)

/-- Start the moving board at the row's sampling coordinate. Leave
the scalar choice independent of both moving coordinates. -/
def privatePhases : Phases d where
  τ _ := 1
  α z := a.shift (e.symm (f true)) * ((z (p true)).toCircle ^ (a.wind (e.symm (f true)) : ℕ))
  turn := continuous_const.mul
    ((AddCircle.continuous_toCircle.comp (continuous_apply (p true))).pow _)
  m := 1
  u := privateRoot a (e.symm (f false)) (p false)
  j := 0
  shift := continuous_const
  m' := n
  u' := v
  j' := j
  θ := θ

local notation "φ" => privatePhases a e f p v j θ

/-- The constant shift required by `all_readings`. -/
theorem private_fixed : ∀ x y, (φ).u.shift x (φ).j = (φ).u.shift y (φ).j :=
  fun _ _ => rfl

/-- On every page the physical angles at the base of the belt
are exactly the two selected entries in the arithmetic palette. -/
theorem private_tint (hs : ∀ b, a.slot (e.symm (f b)) = finSumFinEquiv (.inr (p b)))
    (x : UnitAddTorus (Fin o)) (z : UnitAddTorus (Fin d)) (i : ℕ) :
    angles (φ).u (φ).j (z, (φ).α z * (φ).τ i) = a.tint e (x, z) ∘ f := by
  funext b
  have h := a.tint_apply e (x, z) (e.symm (f b))
  rw [e.apply_symm_apply, hs, RowLaws.join_right] at h
  rw [Function.comp_apply, h, show (φ).τ i = 1 from rfl, mul_one]
  cases b <;> rfl

/-- The private part of a point of the retained level is independent
of the cloud index. -/
theorem sample_angle {l : ℕ} (w : Planning.Setup l) (s : ℕ → ℕ)
    (r : (w.T.retain s).experiment.Outcome) (i t : ℕ) :
    (JointPlan.sample w s r i t).2 = Planning.angle w s r t := by
  rw [Planning.angle, Realization.Rotation.iterate]
  rfl

/-- The moving port at the retained page reads the original palette
at that same orbit position. Radii use depth divided by root order.
The winding has already been applied in the private coordinates. -/
theorem sampled_port {l : ℕ} (w : Planning.Setup l) (s : ℕ → ℕ)
    (r : (w.T.retain s).experiment.Outcome) (i t : ℕ)
    (x : UnitAddTorus (Fin o)) (a : RowLaws.Angles o w.B.d m)
    (e : Fin m ≃ J) (f : Bool → J) (p : Bool → Fin w.B.d)
    (hs : ∀ b, a.slot (e.symm (f b)) = finSumFinEquiv (.inr (p b)))
    (v : Roots w.B.d n) (j : Fin n) (θ : Circle)
    {K : Type} [Field K] (ℓ : PrescribedBranch K) (σ : K →+* ℂ)
    (E : J → ℕ+) (S : J → ℝ)
    (hr : ∀ b, ℓ.S b / (ℓ.e b : ℕ) = S (f b) / (E (f b) : ℕ)) :
    let q := privatePhases a e f p v j θ
    let z := Planning.angle w s r t
    ℓ.port σ (angles q.u q.j (z, q.α z * q.τ (s (r.index i)))) =
      ⟨σ, Puiseux.tint E S (a.tint e (x, (JointPlan.sample w s r i t).2)) ∘ f⟩ := by
  intro q z
  rw [sample_angle]
  dsimp only [q, z]
  rw [private_tint a e f p v j θ hs x]
  refine congrArg (Port.mk (f := .arch) σ) ?_
  funext b
  simp only [Puiseux.tint, Puiseux.rad, Function.comp_apply, hr]

end
end SectionConjecture.LogBound.LeafLinks
