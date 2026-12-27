import SectionConjecture.LogBound.SeedEstimates.SampledFlags

/-!
# Restoring the varying flags in a geometric disk

Proof-ComplexWindow, first section. The comparison flags can be
chosen separately at each height, including the dormant flags at
that centre. The error applies only at the sampled circle. At the
inner radius we instead use the exponential bound for the change
from the centre of this disk.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.HodgeState

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds LimitStates Transport HodgeBounds Schanuel.CAT Filter
open scoped Grid Alphabet Topology

/-- A fixed error per factor and the loss at the central radius
fit in any positive allowance, uniformly over the diagrams of
this format. -/
theorem eventually_room {ε : ℝ} (he : 0 < ε) (N : ℕ) (D : ℝ) :
    ∀ᶠ k : ℝ in atTop, 0 ≤ k ∧ 1 + √(N : ℝ) * |D| ≤ ε * √(Real.log k) := by
  have h := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop he
  exact (eventually_ge_atTop 0).and (h.eventually_ge_atTop _)

variable {a : Arena} [a.FlagInterpolation] [a.Fold] {t : Therm}
    {B : Type} {ι : B → Type} {R : B → ℕ → Type}
    [∀ b, Fintype (ι b)] [∀ b, DecidableEq (ι b)]
    {Y : Type} [AddCommGroup Y] (w : ℤ → ComplexState a t Unit)
    (m : SampleProduct ι R Y)
    {k S C C' β δ ε : ℝ}

/-- Transfer a geometric disk comparison to the actual sampled
flags, without asserting holomorphicity of the sample projection. -/
theorem spec {x f : ℂ → ℝ → Flags ι R} {sector : Set ℝ} {y : ℂ → a Y}
    (holo : WHolo y (specDom S)) (caps : ∀ s ∈ specDom S, Arena.Caps 0 t.width (y s))
    (frozen : ∀ s, ‖s‖ = Real.exp (-S) → ∀ u ∈ sector,
      dist (y s) (m.sample t.width (states w (f s u))) ≤ β)
    (mark : ∀ s, ‖s‖ = Real.exp (-S) → ∀ u ∈ sector, ∀ b r g,
      (f s u b r g).m = (x s u b r g).m)
    (close : ∀ s, ‖s‖ = Real.exp (-S) → ∀ u ∈ sector, ∀ b r g,
      dist ((f s u b r g).roll w) ((x s u b r g).roll w) ≤ δ)
    (hd : 0 ≤ δ)
    (room : β + √(Nat.card m.src.J : ℝ) * δ ≤ ε * √(Real.log k))
    (inner : ∀ s, ‖s‖ ≤ Real.exp (-C' * k) →
      dist (y s) (y 0) ≤ Real.exp (C * k) * ‖s‖)
    (hk : 0 ≤ k) (depth : C ≤ C') (unit : 1 ≤ ε * √(Real.log k)) :
    SpecAt t.width k S C' ε (fun s u => m.sample t.width (states w (x s u))) y sector := by
  refine ⟨holo, caps, fun s hs u hu => ?_, fun s hs => ?_⟩
  · exact (dist_triangle _ _ _).trans ((add_le_add (frozen s hs u hu)
      (sample_flags w m hd (mark s hs u hu) (close s hs u hu))).trans room)
  · refine (inner s hs).trans ((mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans unit

/-- The constant comparison uses the very same marked states
at the centre and at all scalar angles. -/
theorem scalar {Θ : Type} {x : Θ → Flags ι R} {f : Flags ι R}
    (mark : ∀ θ b r g, (f b r g).m = (x θ b r g).m)
    (close : ∀ θ b r g, dist ((f b r g).roll w) ((x θ b r g).roll w) ≤ δ)
    (hd : 0 ≤ δ) (room : √(Nat.card m.src.J : ℝ) * δ ≤ ε * √(Real.log k)) :
    Arena.Caps 0 t.width (m.sample t.width (states w f)) ∧
    ∀ θ, dist (m.sample t.width (states w f)) (m.sample t.width (states w (x θ))) ≤
      ε * √(Real.log k) :=
  ⟨cap_sample w m f, fun θ => (sample_flags w m hd (mark θ) (close θ)).trans room⟩

end
end SectionConjecture.LogBound.SeedEstimates.HodgeState
