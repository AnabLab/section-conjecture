import SectionConjecture.LogBound.KummerPanel.Anchor
import SectionConjecture.LogBound.KummerPanel.Shapes
import SectionConjecture.LogBound.SeedBridge

/-!
# Pinned realizations of the Kummer generators

C1 supplies the anchors in the original coordinates. Rescale each panel
before applying the bridge, then shrink only once for the whole finite list.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization Jacobi.PeriodGeneration

variable [Tangent.Current] {H : Hall}

/-- One Kummer generator, with its anchor in the unscaled coordinates. -/
theorem native_of_anchor {y : H.Aˣ} {z : C(H.Mark, ℂ)}
    (hz : ∀ s, Complex.exp (z s) = H.eval s y) (a : CurveDetection.Anchor (kummerPanel hz)) :
    ∃ d : H.A, d ≠ 0 ∧ ∀ (H' : Hall) (g : Pass H' H), IsUnit (g.ψ d) →
      ∃ i, ∃ b : Box (n := FI.of (Fin 2)) i ((fourPanel hz).pull g),
        b.X.Good ∧ DegreeEstimates.Native RealizableData b.X :=
  SeedBridge.native_of_panel (n := FI.of (Fin 2)) (fourPanel hz) (fourPanel_sound hz)
    (fourPanel_moderate hz) (fourSystem_level hz a.I_mem) ![2, 0] ![1, 0]
    (fourPanel_W hz) (fourPanel_F hz) ((rescale hz).comp (unitMap hz))
    (fourPanel_unit hz) (fourPanel_anchor hz a)

/-- A single principal open works for every member of the finite Kummer family.
All the realizations use the same base change and the prescribed logarithms. -/
theorem native_family {ι : Type} [Finite ι] {y : ι → H.Aˣ} {z : ι → C(H.Mark, ℂ)}
    (hz : ∀ j s, Complex.exp (z j s) = H.eval s (y j))
    (a : ∀ j, CurveDetection.Anchor (kummerPanel (hz j))) :
    ∃ d : H.A, d ≠ 0 ∧ ∀ (H' : Hall) (g : Pass H' H), IsUnit (g.ψ d) →
      ∀ j, ∃ i, ∃ b : Box (n := FI.of (Fin 2)) i ((fourPanel (hz j)).pull g),
        b.X.Good ∧ DegreeEstimates.Native RealizableData b.X := by
  let := Fintype.ofFinite ι
  choose d hd h using fun j => native_of_anchor (hz j) (a j)
  refine ⟨∏ j, d j, Finset.prod_ne_zero_iff.mpr fun j _ => hd j, fun H' g hg j => ?_⟩
  exact h j H' g (isUnit_of_dvd_unit (map_dvd g.ψ (Finset.dvd_prod_of_mem d
    (Finset.mem_univ j))) hg)

end SectionConjecture.LogBound.KummerPanel
