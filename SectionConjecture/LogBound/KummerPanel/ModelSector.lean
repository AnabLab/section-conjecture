import SectionConjecture.LogBound.LegendreBlock.Sector
import SectionConjecture.LogBound.KummerPanel.LegendreComparison
import SectionConjecture.LogBound.KummerPanel.FrameDock
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CuspMeridians

/-!
# A single marked Legendre sector in the integral frame

Choose a lift for x = q(z) and its integral transvection. Translating
the logarithm gives the mark for x = c q(z), with the same turn.
This choice precedes all reductions and the choice of a frame tower.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel.Legendre

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily
open Matrix Filter

local instance : Digit := ⟨2, Nat.prime_two⟩

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

def HasTurn (m : LegendreBlock.Model E) (mark : ℂ → (line E).H.Mark)
    (T : GL Ix ℤ_[2]) : Prop :=
  ∀ᶠ z in high, ∃ e, GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) T =
    GeneralLinearGroup.map (algebraMap ℚ ℚ_[2]) (m.X.shift (mark z) (mark (z+1)) e)

/-- One analytic sector and one integral turn for every finite level. -/
structure Sector (m : LegendreBlock.Model E) (mark : ℂ → (line E).H.Mark)
    (T : GL Ix ℤ_[2]) : Prop where
  cont : ∀ᶠ z in high, ContinuousAt mark z
  coord_eq : ∀ᶠ z in high, coord (mark z) = Puiseux.q z
  ne : T.val - 1 ≠ 0
  sq : (T.val - 1)^2 = 0
  turn : HasTurn m mark T

theorem sector_exists (m : LegendreBlock.Model E) : ∃ mark T, Sector m mark T := by
  obtain ⟨a, _, h, e⟩ := meridian m.X 0
  have ha : ∀ᶠ z in high, coord (a z) = Puiseux.q z := by
    simpa [LegendreBlock.disk_eq] using e
  obtain ⟨T, hn, hs, ht⟩ := m.turn a h.cont ha
  obtain ⟨ne, sq, up⟩ := LegendreBlock.dyadic T hn hs
  refine ⟨a, GeneralLinearGroup.map (algebraMap ℤ ℤ_[2]) T, h.cont, ha, ne, sq, ?_⟩
  unfold HasTurn
  filter_upwards [ht] with z hz
  obtain ⟨d, hd⟩ := hz
  exact ⟨d, by rw [hd]; exact up⟩

private theorem translate (t : ℂ) : Tendsto (fun z => t + z) high high := by
  refine high_basis.tendsto_right_iff.mpr fun u _ => ?_
  exact high_basis.eventually_iff.mpr ⟨u - t.im, trivial, fun z hz => by
    change u < (t + z).im
    rw [Complex.add_im]
    exact sub_lt_iff_lt_add'.mp hz⟩

namespace Sector

variable {m : LegendreBlock.Model E} {mark : ℂ → (line E).H.Mark} {T : GL Ix ℤ_[2]}
  (d : Sector m mark T)

def shifted (mark : ℂ → (line E).H.Mark) (t : ℂ) (z : ℂ) := mark (t + z)

include d

theorem shifted_cont (t : ℂ) : ∀ᶠ z in high, ContinuousAt (shifted mark t) z := by
  filter_upwards [(translate t).eventually d.cont] with z h
  exact h.comp (continuous_const.add continuous_id).continuousAt

theorem shifted_coord (t : ℂ) :
    ∀ᶠ z in high, coord (shifted mark t z) = Puiseux.q t * Puiseux.q z := by
  filter_upwards [(translate t).eventually d.coord_eq] with z h
  exact h.trans (Puiseux.q_add ..)

/-- In the finite frame tower the positive turn acts on the right
by the inverse transvection. -/
theorem shifted_turn (P : ArithmeticSystem.TorsorFrame m.leg.integral) (t : ℂ) (b : ℕ) :
    ∀ᶠ z in high, ∀ a, P.frame b (shifted mark t (z + 1)) a =
      P.frame b (shifted mark t z) ((P.T b).act (rotation (reduced_square T d.sq b) 1) a) := by
  have turn := d.turn
  unfold HasTurn at turn
  filter_upwards [(translate t).eventually turn] with z hz
  obtain ⟨e, he⟩ := hz
  intro a
  rw [shifted, shifted, ← add_assoc, rotation_reduced T d.sq b]
  exact frame_dock P b e T he a

end Sector

open Sector

variable {H : Hall} {m : LegendreBlock.Model H.E}

/-- At any prescribed lift t of the multiplier, a single sector
choice and a single frame tower give the comparisons for all b.
The index j is independent of b. -/
theorem Sector.all_levels {mark : ℂ → (line H.E).H.Mark} {T : GL Ix ℤ_[2]} (d : Sector m mark T)
    (P : ArithmeticSystem.TorsorFrame m.leg.integral)
    (c : H.Eˣ) (t : ℂ) (ht : Puiseux.q t = (c.val : ℂ))
    {y : H.Aˣ} {z : C(H.Mark, ℂ)} (hz : ∀ a, Complex.exp (z a) = H.eval a y) :
    (∃ j : ℕ, ∀ v : Fin 2 → ℤ_[2], ∃ X, quotient (T.val - 1) X = (2 ^ j : ℤ_[2]) • v) ∧
    ∀ b : ℕ, ∃ a : CuspFrame (arc c) (P.T b) (rotation (reduced_square T d.sq b) 1),
      (∀ w i, a.frame w i = P.frame b (shifted mark t w.val) i) ∧
      Nonempty (Comparison c (reduced_square T d.sq b) (P.T b) a y z) := by
  refine ⟨index_bound _ d.ne (by rw [← pow_two, d.sq]), ?_⟩
  intro b
  have coord_eq := d.shifted_coord t
  rw [ht] at coord_eq
  obtain ⟨a, ha⟩ := cusp (F := P.T b) (g := rotation (reduced_square T d.sq b) 1) c
    (shifted mark t) (d.shifted_cont t) coord_eq (P.frame b) (P.continuous_frame b)
    (d.shifted_turn P t b)
  exact ⟨a, ha, compare c _ _ a hz⟩

/-- A comparison for all levels of an integral frame tower, for the
actual model and the given continuous logarithm. The multiplier lift
is arbitrary and may be chosen before applying the theorem. -/
theorem all_levels (m : LegendreBlock.Model H.E)
    (c : H.Eˣ) (t : ℂ) (ht : Puiseux.q t = (c.val : ℂ))
    {y : H.Aˣ} {z : C(H.Mark, ℂ)} (hz : ∀ a, Complex.exp (z a) = H.eval a y) :
    ∃ (mark : ℂ → (line H.E).H.Mark) (T : GL Ix ℤ_[2]) (d : Sector m mark T)
      (P : ArithmeticSystem.TorsorFrame m.leg.integral) (j : ℕ),
      (∀ v : Fin 2 → ℤ_[2], ∃ X, quotient (T.val - 1) X = (2 ^ j : ℤ_[2]) • v) ∧
      ∀ b : ℕ, ∃ a : CuspFrame (arc c) (P.T b) (rotation (reduced_square T d.sq b) 1),
        (∀ w i, a.frame w i = P.frame b (shifted mark t w.val) i) ∧
        Nonempty (Comparison c (reduced_square T d.sq b) (P.T b) a y z) := by
  obtain ⟨mark, T, d⟩ := sector_exists m
  obtain ⟨P⟩ := m.leg.integral.reel
  obtain ⟨⟨j, hj⟩, h⟩ := d.all_levels P c t ht hz
  exact ⟨mark, T, d, P, j, hj, h⟩

end SectionConjecture.LogBound.KummerPanel.Legendre
