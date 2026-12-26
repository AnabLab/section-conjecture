import SectionConjecture.LogBound.PlaneAnchor.Joins
import OAI.NumberTheory.Transcendence.Deep.ATower.Base

/-!
# Arithmetic transport of the graph line

C2.16b of the curve construction (#2721). Cofinal probes detect the
rational class, and cofinal transport equalities identify it on each
of the chosen section rays.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.SectionFrame

open Matrix Module
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Deep
open scoped nonZeroDivisors

private theorem map_to_level {A : ATower.{1} 2} (B : ATower.{0} 2) {b : ℕ}
    (a : A b →+ B b) (r : ℤ_[2]) (x : A b) : a (r • x) = r • a x :=
  adic_smul a r x

/-- Detect the rational generator by finite probes. The probes themselves
need not form a map of towers and may reverse orientation independently.
This is the graph line on the chosen section rays of the C2 comparison. -/
theorem nonzero_of_probes (W : ATower.{1} 2) (x : W.Lim)
    (test : ∀ n, ∃ b ≥ n, ∃ a : W b →+ ZMod (2 ^ b), IsUnit (a (x b))) :
    W.toRat x ≠ 0 := by
  intro hx
  obtain ⟨r, hr⟩ := (IsLocalizedModule.eq_zero_iff (ℤ_[2])⁰ W.toRat).mp hx
  apply nonZeroDivisors.ne_zero r.property
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨b, hb, a, ha⟩ := test n
  have hrb : (r : ℤ_[2]) • x b = 0 := by
    simpa only [Submonoid.smul_def, ATower.Lim.smul_apply, ATower.Lim.zero_apply] using
      congrArg (fun z : W.Lim => z b) hr
  have hmap := map_to_level (A := W) (ATower.base 2) (b := b) a (r : ℤ_[2]) (x b)
  have hmul : PadicInt.toZModPow b (r : ℤ_[2]) * a (x b) = 0 := calc
    _ = (r : ℤ_[2]) • a (x b) :=
      (ATower.smul_base_coeff 2 b (r : ℤ_[2]) (a (x b))).symm
    _ = a ((r : ℤ_[2]) • x b) := hmap.symm
    _ = 0 := by rw [hrb, map_zero]
  have hz : PadicInt.toZModPow b (r : ℤ_[2]) = 0 :=
    ha.mul_right_cancel (by simpa only [zero_mul] using hmul)
  rw [← PadicInt.cast_toZModPow n b hb (r : ℤ_[2]), hz]
  simp

/-- Compare one compatible graph class at each marked end of the section ray.
The finite equalities are for arbitrary arithmetic routes, not just loops.
The passage to common comparison coordinates uses the finite comparisons
of trwindow 94–113 and the chosen Legendre frame in C2 §8. -/
theorem line_of_probes [Tangent.Current] {S J : Hall} {E : Tangent.Edge S.A J.A}
    {n c y : Type} (F : SectionFrame E n c y) (L : ArithmeticSystem 2 J (Fin 2))
    (W : S.Mark → ATower.{1} 2) (x : ∀ s, (W s).Lim)
    (w : ∀ (s t : S.Mark), S.Route (S.loc s) (S.loc t) → (W s).Hom (W t))
    (test : ∀ s n, ∃ b ≥ n, ∃ a : W s b →+ ZMod (2 ^ b), IsUnit (a (x s b)))
    (finite : ∀ s t r n, ∃ b ≥ n, (w s t r).f b (x s b) = x t b)
    (d : ∀ s, Fin 2 → (W s).Rat)
    (ind : ∀ s, LinearIndependent ℚ_[2] (d s))
    (hc : ∀ s, (W s).toRat (x s) =
      ∑ i, algebraMap ℚ ℚ_[2] (F.line s i) • d s i)
    (hw : ∀ s t r, Expresses (L.tr _ _ ((F.ray s).up (F.ray t) r)).val
      ((w s t r).rat ∘ d s) (d t)) :
    F.LineLaw L ∧ ∀ s, F.line s ≠ 0 := by
  constructor
  · intro s t r
    have hlim : (w s t r).lim (x s) = x t := by
      apply ATower.Lim.ext
      intro k
      obtain ⟨b, hb, he⟩ := finite s t r k
      rw [ATower.Hom.lim_apply, ← (x s).compat hb, ← (w s t r).comm hb,
        he, (x t).compat hb]
    have hrat := (w s t r).rat_toRat (x s)
    rw [hlim, hc s, hc t, map_sum] at hrat
    simp only [map_smul] at hrat
    apply funext
    refine Fintype.linearIndependent_iffₛ.mp (ind t) _ _ ?_
    exact ((hw s t r).mulVec (algebraMap ℚ ℚ_[2] ∘ F.line s)).symm.trans hrat
  · intro s hz
    exact nonzero_of_probes (W s) (x s) (test s) (by simpa [hz] using hc s)

end SectionConjecture.LogBound.PlaneAnchor.SectionFrame
