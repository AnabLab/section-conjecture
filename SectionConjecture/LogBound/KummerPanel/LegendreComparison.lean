import SectionConjecture.LogBound.KummerPanel.SectorComparison
import SectionConjecture.LogBound.KummerPanel.LegendreArc

/-!
# The normalized Kummer comparison on the Legendre line

Use marks of the original line along c q(z) on the upper tail.
Shrinking the disk retains the positive step z ↦ z + 1.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open Matrix Filter

private theorem contains_sector {P : ℂ → Prop} (h : ∀ᶠ z in high, P z) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : Puiseux.sector r, P z := by
  obtain ⟨t, _, ht⟩ := high_basis.eventually_iff.mp h
  refine ⟨Real.exp (t * (-2 * Real.pi)), Real.exp_pos _, fun z => ht ?_⟩
  have e := (Puiseux.mem_sector_iff (Real.exp_pos _) z).mp z.property
  rwa [Puiseux.threshold, Real.log_exp, mul_div_cancel_right₀ _
    (mul_ne_zero (by norm_num) Real.pi_ne_zero)] at e

section Mark

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (c : Eˣ)
  {G : Type} [Group G] {F : Torsor (line E).A G} {g : G}

/-- The radius is chosen once for the whole frame. -/
theorem cusp (s : ℂ → (line E).H.Mark)
    (cs : ∀ᶠ z in high, ContinuousAt s z)
    (hs : ∀ᶠ z in high, coord (s z) = (c.val : ℂ) * Puiseux.q z)
    (p : ∀ a : (line E).H.Mark, Sol ((line E).H.loc a).toRingHom F)
    (cont : ∀ b : F, Continuous (fun a => p a b))
    (turn : ∀ᶠ z in high, ∀ b, p (s (z + 1)) b = p (s z) (F.act g b)) :
    ∃ a : CuspFrame (arc c) F g, ∀ z b, a.frame z b = p (s z.val) b := by
  obtain ⟨r, hr, h⟩ := contains_sector (cs.and (hs.and turn))
  let x (z : Puiseux.sector r) := (line E).H.loc (s z.val)
  obtain ⟨hy, hy'⟩ := sums c x (fun z => (h z).2.1)
  refine ⟨⟨r, hr, hy, fun z => (x z).toRingHom, hy', fun z => p (s z.val),
    fun b => (cont b).comp ?_, fun z => (h z).2.2⟩, fun _ _ => rfl⟩
  exact continuous_iff_continuousAt.mpr fun z =>
    (h z).1.comp continuous_subtype_val.continuousAt

end Mark

variable {H : Hall} (c : H.Eˣ) {y : H.Aˣ} {z : C(H.Mark, ℂ)}
  {n : Type} [Fintype n] [DecidableEq n] {b : ℕ} {N : Matrix n n (ZMod (2 ^ b))}
  (hn : N * N = 0) (F : Torsor (line H.E).A (GL n (ZMod (2 ^ b))))
  (a : CuspFrame (arc c) F (rotation hn 1))

/-- Comparison on the actual Legendre pullbacks, retaining both
markings together with the transport formula. -/
abbrev Comparison (y : H.Aˣ) (z : C(H.Mark, ℂ)) :=
  let d := algebraMap H.E H.A c
  Panel hn F a ((chart d 1).pow (order b)) (power c (1 : H.Aˣ) (order b))
    ((chart d y).pow (order b)) (power c y (order b)) y z

theorem compare (hz : ∀ t, Complex.exp (z t) = H.eval t y) :
    Nonempty (Comparison c hn F a y z) :=
  panel_of_sector (D := chart (algebraMap H.E H.A c) 1) (f := pull c (1 : H.Aˣ))
    hn F a hz (arc_constant c) (pulls c (1 : H.Aˣ) (order b)) (pulls c y (order b))

end SectionConjecture.LogBound.KummerPanel.Legendre
