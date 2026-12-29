import SectionConjecture.LogBound.TraceCharts.FourierRay
import SectionConjecture.LogBound.TraceCharts.LeafWindow

/-!
# The full belt of the collected moving gate

Trmean 190–206 and 239–250. Fourier conjugation of the evaluations
on the original belt gives the evaluation of the collected moving unit
of the point leaf. The ordinary roots move on a common ray. The extra
singleton sample and branch of the outer leaf leave the arguments fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence PeriodBounds
open VolumeComparison Puiseux Groups HodgeBounds FourierGates
open Schanuel.Window MovingGates FullRows InternalSheets

variable {J K X : Type} [Fintype J] [DecidableEq J] [Field K]
  [Fintype X] [DecidableEq X] (js jc : J) (τ : qbar →+* ℂ)
  (φ : K →+* qbar) (w : J → ℂ) {n : ℕ} [NeZero n]

omit [Fintype J] in
/-- Sample zero gives the original tuple before the projection. -/
theorem read_zero (ω : ℂ) :
    FourierPump.read js jc ω w (0 : Fin n) (0 : Fin 1) = w := by
  funext j
  simp [FourierPump.read, coe_sample]

omit [Fintype J] in
/-- The singleton indices in a point leaf add no rotation. -/
theorem read_singleton (ω : ℂ) (l b : Fin 1) :
    FourierPump.read js jc ω w l b = w := by
  rw [Subsingleton.elim l 0, Subsingleton.elim b 0, read_zero]

/-- Evaluation at all actual samples, with both directions of
absolute convergence. The branch orders inside the gate are arbitrary. -/
theorem moving_prism (g : Air J K X) (hj : js ≠ jc)
    (M : Fin n → (Matrix X X ℂ)ˣ)
    (hm : ∀ l : Fin n, let z := FourierPump.read js jc 1 w l (0 : Fin 1)
      ∃ h : AbsoluteGate (τ.comp φ) z g, M l = evalUnit (τ.comp φ) z g h) :
    let u := upU φ (FourierPump.pumpU js jc 1 n 1 IsPrimitiveRoot.one g)
    ∃ h : AbsoluteGate τ w u,
      prismUnit (fun l (_ : Fin 1) => M l) = evalUnit τ w u h := by
  have ha : AbsoluteGate (τ.comp φ) w g := by
    simpa only [read_zero] using (hm 0).choose
  let v := FourierPump.pumpU js jc 1 n 1 IsPrimitiveRoot.one g
  have hv : AbsoluteGate (τ.comp φ) w v := ha.pump js jc 1 n 1 IsPrimitiveRoot.one
  refine ⟨⟨(absoluteM_up φ τ w v.val).mpr hv.1, (absoluteM_up φ τ w v.inv).mpr hv.2⟩, ?_⟩
  apply Units.ext
  change Pump.prism (fun l (_ : Fin 1) => (M l).val) = evalM τ w (upU φ v).val
  rw [upU_val, evalM_up, show v.val = FourierPump.pump js jc 1 n 1 g.val from rfl,
    FourierPump.pump_eval js jc 1 (τ.comp φ) w g.val IsPrimitiveRoot.one hj ha.1, map_one]
  congr 1
  funext l b
  rw [Subsingleton.elim b 0, (hm l).choose_spec]
  rfl

/-- Apply the Fourier comparison on the germ used by
`GraphData.assigned_at_end`. Only the original finite belt is sampled. -/
theorem moving_prism_ray (d : Axes J) (g : Air J K X) (hj : js ≠ jc)
    (M : ℂ → Fin n → (Matrix X X ℂ)ˣ)
    (hm : ∀ l : Fin n, ∀ᶠ z : ℂ in 𝓝 0,
      let y := ordinaryRay d (FourierPump.read js jc 1 w l (0 : Fin 1)) z
      ∃ h : AbsoluteGate (τ.comp φ) y g, M z l = evalUnit (τ.comp φ) y g h)
    (ω : ℂ) (a b : Fin 1) :
    ∀ᶠ z : ℂ in 𝓝 0,
      let u := upU φ (FourierPump.pumpU js jc 1 n 1 IsPrimitiveRoot.one g)
      let y := ordinaryRay d (FourierPump.read js jc ω w a b) z
      ∃ h : AbsoluteGate τ y u,
        prismUnit (fun l (_ : Fin 1) => M z l) = evalUnit τ y u h := by
  filter_upwards [Filter.eventually_all.mpr hm] with z hz
  rw [read_singleton]
  apply moving_prism js jc τ φ (ordinaryRay d w z) g hj (M z)
  intro l
  have e : FourierPump.read js jc 1 (ordinaryRay d w z) l (0 : Fin 1) =
      ordinaryRay d (FourierPump.read js jc 1 w l (0 : Fin 1)) z := by
    funext j
    by_cases h : j ∈ d.free <;> simp [FourierPump.read, ordinaryRay, h, mul_assoc]
  rw [e]
  exact hz l

end
end SectionConjecture.LogBound.TraceCharts
