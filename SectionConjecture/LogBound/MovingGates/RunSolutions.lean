import SectionConjecture.LogBound.MarkedCharts.PrincipalPath
import SectionConjecture.LogBound.MovingGates.Meter

/-!
# Convergent system sections on the common parameter ring

Trmark 397–425. At each of two parameters strictly inside the paid
polydisc, the distinguished root variable must be nonzero. The
constant Taylor coefficient then gives absolute convergence of the
underlying marking. This puts an entire system section on the same
ring as the normalized coordinate radicals.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MovingGates.Runs

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith Real
open MarkedCharts.LevelFactors EtalePathAction

variable {J A G : Type} [Fintype J] [DecidableEq J] [CommRing A] [Group G]
    {C : PuncturedLineData A} {F : Torsor C.B G}
    {e : J → ℕ+} {j₀ : J} {w : Ink J} {χ : F.A →+* Puiseux J qbar}
    (hχ : Runs w e j₀ χ) {v : Emb qbar} {z z' : J → completedAt v.base}

include hχ in
/-- At order zero the only possible pole is at the distinguished variable. -/
theorem absolute (hz : ∀ j, ‖z j‖ < rad e (w.h v) j) (hn : z j₀ ≠ 0) (a : F.A) :
    Absolute v.cHom z (χ a) := by
  obtain ⟨t, ht, H⟩ := hχ
  obtain ⟨m, o, hm⟩ := H a
  have h₀ : χ a = PowerSeries.coeff 0 (t a) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ht.center]
  rw [h₀]
  obtain ⟨r, hr, hz'⟩ := ArcGates.exists_rad_of_lt e hz
  let s := Function.update r j₀ (-(((e j₀ : ℕ) : ℝ) * log ‖z j₀‖))
  have he : 0 < ((e j₀ : ℕ) : ℝ) := by positivity
  have hp := norm_pos_iff.mpr hn
  have hs : ∀ j, w.h v j < s j := by
    intro j
    by_cases hj : j = j₀
    · subst j
      rw [show s j₀ = _ from Function.update_self ..]
      have h := hz j₀
      rw [rad, ← log_lt_log_iff hp (exp_pos _), log_exp] at h
      have h' : w.h v j₀ / ((e j₀ : ℕ) : ℝ) < -log ‖z j₀‖ := by linarith
      rw [div_lt_iff₀ he] at h'
      linarith
    · simpa [s, hj] using hr j
  have heq : ‖z j₀‖ = rad e s j₀ := by
    simp only [rad, s, Function.update_self]
    rw [neg_div, neg_neg, mul_div_cancel_left₀ _ he.ne', exp_log hp]
  have hi : Inside e (pin e j₀ (0 + m)) s z := by
    constructor
    · intro j
      by_cases hj : j = j₀
      · subst j; exact heq.le
      · simpa [rad, s, hj] using hz' j
    · intro j hj
      by_cases h : j = j₀
      · subst j; exact heq
      · simp [pin, h] at hj
  have hb := (hm v 0).quote
  exact hb.bulk.guard.absolute hb.pole hi hs () ()

variable (hz : ∀ j, ‖z j‖ < rad e (w.h v) j) (hn : z j₀ ≠ 0)
    (hz' : ∀ j, ‖z' j‖ < rad e (w.h v) j) (hn' : z' j₀ ≠ 0)
    {ρ : C.B →+* ↥(absoluteRing v.cHom z ⊓ absoluteRing v.cHom z')}
    (base : ∀ a, χ (algebraMap C.B F.A a) = (ρ a).val)

/-- One system solution over both evaluation maps of `principal_path`. -/
def solution (hχ : Runs w e j₀ χ)
    (hz : ∀ j, ‖z j‖ < rad e (w.h v) j) (hn : z j₀ ≠ 0)
    (hz' : ∀ j, ‖z' j‖ < rad e (w.h v) j) (hn' : z' j₀ ≠ 0)
    (base : ∀ a, χ (algebraMap C.B F.A a) = (ρ a).val) : Sol ρ F.A where
  toRingHom := χ.codRestrict _ (fun a => ⟨hχ.absolute hz hn a, hχ.absolute hz' hn' a⟩)
  commutes' r := Subtype.ext (base r)

include hχ hz hn hz' hn' base in
/-- Apply the single path from `principal_path` to a moving system
with a priced section. Its two readings use the same translate. -/
theorem at_path [ConnectedSpace (PrimeSpectrum C.B)]
    (τ : completedAt v.base →+* ℂ) :
    let x := atParameter τ
      (show absoluteRing v.cHom z ⊓ absoluteRing v.cHom z' ≤ absoluteRing v.cHom z from inf_le_left)
    let y := atParameter τ
      (show absoluteRing v.cHom z ⊓ absoluteRing v.cHom z' ≤ absoluteRing v.cHom z' from inf_le_right)
    ∀ p : Line (x.comp ρ) (y.comp ρ),
      (∀ s : Sol ρ F.A, sol p (s.map x) = s.map y) →
      ∀ t : Sol (x.comp ρ) F.A, ∃! g : G,
        (∀ a, τ (eval v.cHom z (F.push g χ a)) = t a) ∧
        (∀ a, τ (eval v.cHom z' (F.push g χ a)) = sol p t a) := by
  intro x y p hp t
  let s := hχ.solution hz hn hz' hn' base
  obtain ⟨g, ⟨hx, hy⟩, hu⟩ := transport_translate p F s (hp s) t
  exact ⟨g, ⟨DFunLike.congr_fun hx, DFunLike.congr_fun hy⟩,
    fun k hk => hu k ⟨Sol.ext hk.1, Sol.ext hk.2⟩⟩

end SectionConjecture.LogBound.MovingGates.Runs
