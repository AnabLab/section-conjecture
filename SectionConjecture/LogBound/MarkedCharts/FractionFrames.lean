import SectionConjecture.LogBound.MarkedCharts.LevelFactors
import SectionConjecture.LogBound.MarkedCharts.FractionCut
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complex frames with prescribed logarithms at every dyadic level

Use one tuple for all levels. Repeated names are allowed when their
prescribed logarithms agree. Only unused coordinates take the principal
logarithm, and the system sections are unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open Matrix OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems PeriodLemmas.Kummer
open TorusCharts.LevelMarkings DyadicCover

variable {R I J N : Type} [CommRing R] {ι : N → Type}
    [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {b : ℕ}

/-- Fill out the frame from the system points and the selected logarithms.
The resulting generator and point roots agree with the fractions used in
the Kummer transport formula at every shorter level. -/
theorem fraction_frames (F : ∀ n, Torsor R (GL (ι n) (ZMod (2 ^ (b + 1)))))
    (u : I → Rˣ) (x : R →+* ℂ) (g : ∀ n, Sol x (F n).A)
    (sel : J → I) (z : J → ℂ) (hz : ∀ j, Complex.exp (z j) = x (u (sel j)))
    (compatible : ∀ j k, sel j = sel k → z j = z k) :
    ∃ f : Frames (family F u) x, (∀ n, f (.inl n) = g n) ∧
      ∀ l (hl : l ≤ b + 1),
        (((roots F u x).atLevel hl f).ζ : ℂ) = fraction 2 l tau ∧
        ∀ j, (((roots F u x).atLevel hl f).r (sel j) : ℂ) = fraction 2 l (z j) := by
  let d (i : I) := Complex.log (x (u i))
  let w := Function.extend sel z d
  have hf : Function.FactorsThrough z sel := by
    intro j k h
    exact compatible j k h
  have hw (j : J) : w (sel j) = z j := hf.extend_apply d j
  have he (i : I) : Complex.exp (w i) = x (u i) := by
    by_cases h : ∃ j, sel j = i
    · obtain ⟨j, rfl⟩ := h
      rw [hw, hz]
    · rw [show w i = d i from Function.extend_apply' z d i h]
      exact Complex.exp_log ((u i).isUnit.map x).ne_zero
  let ζ : ℂˣ := Units.mk0 (fraction 2 (b + 1) tau) (fraction_ne 2 _ _)
  have hζ : ζ ^ (2 ^ b : ℕ) = Units.map x.toMonoidHom (-1 : Rˣ) := by
    apply Units.ext
    change fraction 2 (b + 1) tau ^ (2 ^ b : ℕ) = x (-1)
    rw [fraction_half, map_neg, map_one]
  let r (i : I) : ℂˣ := Units.mk0 (fraction 2 (b + 1) (w i)) (fraction_ne 2 _ _)
  have hr (i : I) : r i ^ (2 ^ (b + 1) : ℕ) = Units.map x.toMonoidHom (u i) := by
    apply Units.ext
    exact (fraction_raise 2 (b + 1) (w i)).trans (he i)
  let f := nominate F u g ζ hζ r hr
  have gen : ((roots F u x).long f).ζ = ζ :=
    congrArg Subtype.val ((values (-1 : Rˣ) b x).apply_symm_apply ⟨ζ, hζ⟩)
  have coord (i : I) : ((roots F u x).long f).r i = r i :=
    congrArg Subtype.val ((values (u i) (b + 1) x).apply_symm_apply ⟨r i, hr i⟩)
  refine ⟨f, fun _ => rfl, ?_⟩
  intro l hl
  constructor
  · change (((roots F u x).long f).ζ : ℂ) ^ (2 ^ (b + 1 - l) : ℕ) = _
    rw [gen]
    exact fraction_cut hl tau
  · intro j
    change (((roots F u x).long f).r (sel j) : ℂ) ^ (2 ^ (b + 1 - l) : ℕ) = _
    rw [coord, ← hw j]
    exact fraction_cut hl (w (sel j))

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
