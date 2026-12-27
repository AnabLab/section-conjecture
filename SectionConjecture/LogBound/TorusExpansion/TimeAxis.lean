import SectionConjecture.LogBound.InternalSheets.GateEndpoints
import SectionConjecture.LogBound.TorusExpansion.SampleTime

/-!
# One arc time from the ordinary angles

Trsync 37–47 and 125–128, trchoice 6–9. The time coordinate belongs
to the ordinary angles fixed before selecting the private rotation.
Different rows may use different root orders at that coordinate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open InternalSheets PriceRows RowLaws SignedSamples

variable {c : Parameters} {κ : ℝ} {hk : 2 ≤ κ} {b j n : ℕ} {q : ℝ}
  {m : MarkedRows hk b j n q (c.ordinary + c.privateDim)} {t : m.L}
  {d : Fin c.ordinary} {K : ℝ} {E : ℕ+} {ζ : Circle}

/-- Placement in the ordinary angles. Depth, winding and phase refer to
the time itself, after raising the root to the row's own order. -/
structure TimeAxis (d : Fin c.ordinary) (K : ℝ) (E : ℕ+) (ζ : Circle)
    (m : MarkedRows hk b j n q (c.ordinary + c.privateDim)) (t : m.L) : Prop where
  slot : m.slot t = finSumFinEquiv (.inl d)
  depth : m.S t = K
  power : m.wind t * m.e t = E
  phase : m.shift t ^ (m.e t : ℕ) = ζ

/-- Read the physical time of a single marked row. The embedding, prices
and private angle do not enter its value. -/
theorem TimeAxis.read (h : TimeAxis d K E ζ m t) {ι : Type} (x : Arch c b ι) :
    tint m.e m.S (palette m x).2 t ^ (m.e t : ℕ) =
      (Real.exp (-K) : ℂ) * ((ζ * (x.1.2.1 d).toCircle ^ (E : ℕ) : Circle) : ℂ) := by
  have hw : (m.wind t : ℕ) * (m.e t : ℕ) = (E : ℕ) :=
    congrArg (fun a : ℕ+ => (a : ℕ)) h.power
  rw [tint_time_eq, h.depth, ← Circle.coe_pow, palette_apply, h.slot, RowLaws.join_left,
    mul_pow, h.phase, ← pow_mul, hw]

/-- Use a single nonzero time at depth K for the whole family, including
all observations with this ordinary angle. The cloud and replica indices,
the number of markings and the strike can vary with the row. -/
theorem common_time {A : Type*} {b j n : A → ℕ} {q : A → ℝ}
    (m : ∀ a, MarkedRows hk (b a) (j a) (n a) (q a) (c.ordinary + c.privateDim))
    (t : ∀ a, (m a).L) (h : ∀ a, TimeAxis d K E ζ (m a) (t a)) (u : UnitAddCircle) :
    ∃ τ : ℂ, τ ≠ 0 ∧ ‖τ‖ = Real.exp (-K) ∧
      ∀ (a : A) {ι : Type} (x : Arch c (b a) ι), x.1.2.1 d = u →
        tint (m a).e (m a).S (palette (m a) x).2 (t a) ^ ((m a).e (t a) : ℕ) = τ := by
  let τ := (Real.exp (-K) : ℂ) * ((ζ * u.toCircle ^ (E : ℕ) : Circle) : ℂ)
  have hτ : ‖τ‖ = Real.exp (-K) := by
    unfold τ
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨τ, norm_pos_iff.mp ((Real.exp_pos _).trans_eq hτ.symm), hτ, ?_⟩
  intro a ι x hx
  rw [(h a).read x, hx]

end
end SectionConjecture.LogBound.TorusExpansion
