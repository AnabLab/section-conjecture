import SectionConjecture.LogBound.SeedCategory.ArcFrames
import OAI.AlgebraicGeometry.ZilberPink.Availability.ArcInput
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CollisionLimitFiltrationPropagation
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Flags
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.GL

/-!
# Doubt 2: changing the adapted frame on one actual arc

Part of #2721 (oai-miner's review, comment 8107064145, section 2). This applies
`arcFlag_eq_of_adapted` (`ArcFrames.lean`) to the data of `ArcInput.strings`: one internal Hodge
estimate `X`, one pick `p`, one marking `y` and one slope `a` (the same parameterized ray), and two
adapted gauges, the gauge `(X.g, X.e)` of `X` and another `(g, e)`.

`arcFlag_regauge`: if `W₁` and `W₂` are ready formal transports whose labels are the two gauges'
labels (`ArcInput.labels`), `W₁` specializes along the ray as in `FormalSpecialization`, and `W₂`
specializes to the same connection and to the frame in the gauge `g`, then `W₁.F = W₂.F`. The
hypotheses on `W₂` are the two fields of `FormalSpecialization` for the estimate regauged by
`(g, e)`, written on the markings of `X` (the regauged family's marking type is not
definitionally that of `X`); only the frame field changes, since `HodgeEstimate.form` does not
see the gauge.

Separate, and not done here: the actual production of the second specialization. Nothing here
shows that the packet constructor (`lifts`, through `ArcInput.strings`) produces a formal
transport for a second gauge along the ray it uses (`r.tread i c`; `TestFamily.cue` hides the
slope). If `packet_on` has to be strengthened to keep that ray, that is a further step.

The two inputs of `arcFlag_eq_of_adapted`:
* the straight set `{z | X.straight y a z}` is infinite: OAI's `CollisionLimit.line_leg` gives
  a disc of straight parameters around `0` for every standard `y`, `a` (even `a = 0`), so a
  standard injective sequence of straight parameters exists (`exists_straight_seq`); transfer it
  and evaluate it at the standard naturals;
* where both frames are units, both push the standard flag to the same internal flag: both are
  `☆(X.V.Fd x)` by `PeriodVariation.Adapts`, read through `asFlt_std`, `asFlt_push` and
  `asMat_isUnit`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open _root_.OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems FormalFlags
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation (push std)
open Matrix Transport HodgeMetric Availability Nonstandard
open scoped LaurentSeries

variable [Tangent.Current]

/-- A standard straight leg contains an injective sequence of parameters. -/
theorem exists_straight_seq {n : Type} [DecidableEq n] [Fintype n] (Y : HodgeEstimate n)
    (y : Y.B.D.Mark) (a : Y.ι → ℂ) :
    ∃ f : ℕ → ℂ, Function.Injective f ∧ ∀ k, Y.Straight y a (f k) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (FlagGeneration.CurveDetection.CollisionLimit.line_leg (B := Y.B) y a)
  refine ⟨fun k => ((r / (k + 2) : ℝ) : ℂ), fun k l hkl => ?_, fun k => (h ?_).2⟩
  · have h2 : r / ((k : ℝ) + 2) = r / ((l : ℝ) + 2) := Complex.ofReal_injective hkl
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    have h3 := mul_left_cancel₀ hr.ne' h2
    exact_mod_cast (by linarith : (k : ℝ) = l)
  · rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact div_lt_self hr (by linarith [k.cast_nonneg (α := ℝ)])

/-- The frame of a Hodge estimate in another gauge `g` (`HodgeEstimate.frame` is the case
`g = Y.g`). -/
def frameIn {n : Type} [DecidableEq n] [Fintype n] (Y : HodgeEstimate n) (g : Matrix n n Y.B.A)
    (y : Y.B.D.Mark) : Matrix n n ℂ :=
  g.map (faceVal Y.B y)

/-- `frameIn` in the estimate's own gauge is its frame. -/
theorem frameIn_self {n : Type} [DecidableEq n] [Fintype n] (Y : HodgeEstimate n)
    (y : Y.B.D.Mark) : frameIn Y Y.g y = Y.frame y := rfl

/-- **Doubt 2: changing the adapted frame on one actual arc.** Along one parameterized ray
(pick `p`, marking `y`, slope `a`) of an internal Hodge estimate `X`, two ready formal
transports which specialize to the same connection and to the frames in two adapted gauges
`(X.g, X.e)` and `(g, e)`, with the matching labels, have the same formal arc flag. -/
theorem arcFlag_regauge : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {n : Ix} [Finite n.E]
    (X : EstimateFamily n) (S : Scale) (p : S.Pick) (y : X.Mark) (a : X.Slope)
    (g : ★(Matrix n.α n.α X.B.A)) (e : ★(n.α → ℤ)),
    ☆(X.V.Adapts X.g X.e) → ☆(X.V.Adapts g e) →
    ∀ (W₁ W₂ : FormalTransport S.K n.E), W₁.Ready → W₂.Ready →
    (fun r => (W₁.e r : ★ℤ)) = asVec ℤ n.E ✧X.e →
    (fun r => (W₂.e r : ★ℤ)) = asVec ℤ n.E ✧e →
    X.FormalSpecialization S p y a W₁ →
    (∀ r c, SpecializesOn (S.twist p) {z | X.straight y a z} (W₂.ω r c)
      (fun z => X.form (X.visit y a z) a r c)) →
    (∀ r c, SpecializesOn (S.twist p) {z | X.straight y a z} (W₂.G r c)
      (fun z => asMat ℂ n.E n.E ✧(frameIn X g ⬡(X.visit y a z)) r c)) →
    W₁.F = W₂.F := by
  eventually M =>
  intro _ _ n _ X S p y a g e hX hg W₁ W₂ h₁ h₂ l₁ l₂ F₁ ω₂ G₂
  have hZ : {z | X.straight y a z}.Infinite := by
    obtain ⟨f, hf⟩ : ∃ f : ★(ℕ → ℂ), ☆(Function.Injective f ∧ ∀ k, X.Straight y a (f k)) := by
      transfer
      exact exists_straight_seq _ _ _
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => (☆(f ⬡((k : ★ℕ))) : ★ℂ)) (fun k l hkl => ?_) (fun k => ?_)
    · have : (k : ★ℕ) = l := by
        transfer [hf, hkl]
        exact hf.1 hkl
      exact_mod_cast this
    · show ☆(X.Straight y a ⬡(☆(f ⬡((k : ★ℕ)))))
      transfer [hf]
      exact hf.2 _
  refine arcFlag_eq_of_adapted (S.twist p) hZ W₁ W₂ h₁ h₂ (fun z => X.form (X.visit y a z) a)
    (fun z => X.frame (X.visit y a z))
    (fun z => asMat ℂ n.E n.E ✧(frameIn X g ⬡(X.visit y a z))) F₁.form ω₂ F₁.frame G₂ ?_
  intro z _ u₁ u₂
  rw [‡(asFlt_std ℂ) n.E _ _ l₁, ‡(asFlt_std ℂ) n.E _ _ l₂, ‡(asFlt_push ℂ), ‡(asFlt_push ℂ)]
  rw [‡(asMat_isUnit ℂ)] at u₁ u₂
  congr 1
  transfer [hX, hg, u₁, u₂]
  exact (hX _ u₁).symm.trans (hg _ u₂)

end SectionConjecture.LogBound.SeedCategory
