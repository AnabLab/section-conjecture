import SectionConjecture.LogBound.SeedEstimates.IssuedJet
import SectionConjecture.LogBound.SeedEstimates.RadialClear

/-!
# Read all projected arms on one rooted edge

Trmark 155–174, 187–220 and 249–267. The compact set and the
formula determine the radius, before ordering or taking any finite
level. The ordered model then determines the squares, before either
the reference path or the moved path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Grid
open Transport.PeriodCalibration Transport.Transit Matrix GeneratingLine
open scoped unitInterval Real

variable {F : IntermediateField ℚ ℂ} {L : Type} [Fintype L] {c v : L → F}
    (Q : Formula c v) (O : VariationTuple) (e : ∀ j, Option (O.t j).ι → L)

omit [Fintype L] in
/-- At a fixed clearance radius the arms need only the arithmetic data. -/
theorem formula_cap_at {K : Set (L → ℂ)} {r : ℝ}
    (disks : ∀ j, ArmDisk Q O e K r j) :
    ∀ {R W : Type} [CommRing R] [CommRing W] {E : Edge R W} {J : Hall} {C : Cage J}
      (hK : ∀ j, (O.t j).E ≤ J.E) (hF : F ≤ J.E) (b : L → J.A)
      (p : J.A →+* E.A) (m : C.W.A →+* W) (d : ℕ+)
      (leg : ∀ j, Pass C.W (O.B j).U),
      (∀ j, Q.Issued b (O.B j) (hK j) hF d p m (e j) (leg j)) →
    ∃ A : ∀ j, Arm E (O.B j) d, (∀ j, (A j).sq.openMap = m.comp (leg j).ψ) ∧
    ∀ {φ s τ} (f : O.RayLift φ s τ) {a : Ray E.A} {x : R →+* ℂ} {u : W →+* ℂ},
      E.Runs a x u → (∀ t, a.point t E.t ≠ 0 → a.z t = rayLog τ t / d.val) →
      (∀ t : I, t ≠ 0 → a.point t E.t ≠ 0) → ‖Puiseux.q τ‖ ≤ r →
      (∀ t, (a.point t).comp (p.comp (algebraMap J.E J.A)) = algebraMap J.E ℂ) →
      (∀ t, a.point t ∘ p ∘ b ∈ K) →
      (∀ j t i, a.point t (p (b (e j (some i)))) = (O.a j).line φ s t i) →
      Clear f (onRay A a) r ∧
      AlongCap E f (onRay A a) (Puiseux.q τ) x a (fun j => (A j).sq) d := by
  intro R W _ _ E J C hK hF b p m d leg given
  unfold Formula.Issued at given
  choose A op coord field val using given
  refine ⟨A, op, ?_⟩
  intro φ s τ f a x u runs log punctured size coeff mem line
  have ht (j t i) : a.point t ((A j).base ((O.B j).face.X i)) = (O.a j).line φ s t i := by
    rw [coord, line]
  refine ⟨?_, along_arms f A runs log punctured (fun j z => ?_) ht⟩
  · let β (t : I) := a.point t ∘ p ∘ b
    have eq : onRay A a =
        fun j t => Q.correction (β t) ((t : ℝ) * Puiseux.q τ) ∘ e j := by
      funext j t i
      have k : (a.point t).comp (p.comp (Plain.fieldHom J hF)) = algebraMap F ℂ :=
        RingHom.ext fun z => RingHom.congr_fun (coeff t) (IntermediateField.inclusion hF z)
      exact (val j _ k i).trans (by rw [root_value runs log punctured]; rfl)
    rw [eq]
    exact clear_of_arm_disks Q O e disks f β
      (continuous_pi fun _ => continuous_points.mp runs.cont _)
      mem size line
  · rw [field]
    exact RingHom.congr_fun (coeff 0) (IntermediateField.inclusion (hK j) z)

/-- A single set of squares for all compatible paths on a given chart. -/
theorem formula_cap (K : Set (L → ℂ)) (compact : IsCompact K)
    (good : ∀ b ∈ K, ∀ j, (fun i => b (e j (some i))) ∈ (O.B j).face.good) :
    ∃ r : ℝ, 0 < r ∧
    ∀ {R W : Type} [CommRing R] [CommRing W] {E : Edge R W} {J : Hall} {C : Cage J}
      (hK : ∀ j, (O.t j).E ≤ J.E) (hF : F ≤ J.E) (b : L → J.A)
      (p : J.A →+* E.A) (m : C.W.A →+* W) (d : ℕ+)
      (leg : ∀ j, Pass C.W (O.B j).U),
      (∀ j, Q.Issued b (O.B j) (hK j) hF d p m (e j) (leg j)) →
    ∃ A : ∀ j, Arm E (O.B j) d, (∀ j, (A j).sq.openMap = m.comp (leg j).ψ) ∧
    ∀ {φ s τ} (f : O.RayLift φ s τ) {a : Ray E.A} {x : R →+* ℂ} {u : W →+* ℂ},
      E.Runs a x u → (∀ t, a.point t E.t ≠ 0 → a.z t = rayLog τ t / d.val) →
      (∀ t : I, t ≠ 0 → a.point t E.t ≠ 0) → ‖Puiseux.q τ‖ ≤ r →
      (∀ t, (a.point t).comp (p.comp (algebraMap J.E J.A)) = algebraMap J.E ℂ) →
      (∀ t, a.point t ∘ p ∘ b ∈ K) →
      (∀ j t i, a.point t (p (b (e j (some i)))) = (O.a j).line φ s t i) →
      Clear f (onRay A a) r ∧
      AlongCap E f (onRay A a) (Puiseux.q τ) x a (fun j => (A j).sq) d := by
  obtain ⟨r, pos, disks⟩ := arm_disks Q O e K compact good
  exact ⟨r, pos, formula_cap_at Q O e disks⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
