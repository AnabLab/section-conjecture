import SectionConjecture.LogBound.KummerPanel.Realization
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.EtaleMap
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths

/-!
# Transporting the Kummer localization to the common cover

The anchors of the logarithms can be constructed on an earlier open.
Only the shrinking element needs to be pulled to the common level cover.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization Jacobi.PeriodGeneration
open KummerPanel

variable {H S J : Hall}

lemma finite_etale_injective (f : Pass J S) (he : f.ψ.Etale) (hf : f.ψ.Finite) :
    Function.Injective f.ψ := by
  obtain ⟨x, hx⟩ := S.dense_loc_injective.nonempty
  obtain ⟨t, rfl⟩ := f.onto he hf x
  intro a b h
  apply hx
  change S.eval (f.lift t) a = S.eval (f.lift t) b
  rw [f.eval_lift, RingHom.comp_apply, RingHom.comp_apply, h]

/-- On the common cover a single nonzero element suffices for every
Kummer generator. Each box still refers to the specified logarithm. -/
theorem kummer_on_cover [Tangent.Current] {ι : Type} [Finite ι]
    {y : ι → H.Aˣ} {z : ι → C(H.Mark, ℂ)} (hz : ∀ j s, Complex.exp (z j s) = H.eval s (y j))
    (hi : Complex.I ∈ H.E) (p : Pass S H)
    (a : ∀ j, CurveDetection.Anchor ((kummerPanel (hz j)).pull p))
    (f : Pass J S) (he : f.ψ.Etale) (hf : f.ψ.Finite) :
    ∃ d : J.A, d ≠ 0 ∧ ∀ (K : Hall) (g : Pass K J), IsUnit (g.ψ d) →
      ∀ j, ∃ i, ∃ b : Box (n := FI.of (Fin 2)) i
        ((fourPanel (hz j)).pull (p.comp (f.comp g))),
        b.X.Good ∧ DegreeEstimates.Native RealizableData b.X := by
  let := Fintype.ofFinite ι
  choose d hd h using fun j => native_of_pulled_anchor (hz j) hi p (a j)
  have hn : ∏ j, d j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hd j
  refine ⟨f.ψ (∏ j, d j), fun e => hn (finite_etale_injective f he hf
    (e.trans (map_zero f.ψ).symm)), fun K g hg j => ?_⟩
  exact h j K (f.comp g) (isUnit_of_dvd_unit
    (map_dvd (f.comp g).ψ (Finset.dvd_prod_of_mem d (Finset.mem_univ j))) hg)

end SectionConjecture.LogBound.SeedBridge
