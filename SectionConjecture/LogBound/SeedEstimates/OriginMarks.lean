import SectionConjecture.LogBound.TorusCharts.PairedCentres
import SectionConjecture.LogBound.SeedEstimates.PairedLegs

/-!
# The central desk marks cover every point over the translated origin

The only mark condition needed for this step is the evaluation
identity from the first clause of the marked spread.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusCharts.ScalarChart.Pullback

open SAV AV Vertical JointPlan.Centres
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {k : Type} [Field k] [IsAlgClosed k] {G : AbVar k} {n : ℕ}
    {V : Family G n} {O : OriginChart G} {T : V.B k} {τ : Type}
    {U : ScalarChart (V := V) T τ} {s : V.Normalized O} (M : U.Pullback s)

def complexOrigin (ψ : k →+* ℂ) : Sol (algebraMap ℤ ℂ) (Localization.Away M.d) :=
  ⟨ψ.comp M.zeroPoint, fun _ => by simp⟩

variable {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    [Module.Free (Localization.Away M.d) (M.Cover A)]
    [Module.Finite (Localization.Away M.d) (M.Cover A)]
    [Algebra.Etale (Localization.Away M.d) (M.Cover A)]

set_option maxHeartbeats 400000 in
theorem origin_marks (ψ : k →+* ℂ) (D : Hall) (δ : D.A →+* A)
    (m : Sol U.centre.toRingHom A → D.Mark)
    (marked : ∀ a, D.eval (m a) = ψ.comp (a.toRingHom.comp δ))
    (z : Sol (algebraMap ℤ ℂ) (M.Cover A))
    (above : z.restrict (Localization.Away M.d) = M.complexOrigin ψ) :
    ∃ a, z.toRingHom.comp ((M.fromSpread A).comp δ) = D.eval (m a) := by
  let y : Sol (ψ.comp M.zeroPoint) (M.Cover A) :=
    ⟨z.toRingHom, fun b => congrArg
      (fun v : Sol (algebraMap ℤ ℂ) (Localization.Away M.d) => v b) above⟩
  obtain ⟨x, hx⟩ := (liftsAt (E := M.Cover A) M.zeroPoint ψ).surjective y
  refine ⟨M.fibreEquiv A x, ?_⟩
  rw [marked]
  change y.toRingHom.comp ((M.fromSpread A).comp δ) = _
  rw [← hx] <;> rfl

end SectionConjecture.LogBound.TorusCharts.ScalarChart.Pullback
