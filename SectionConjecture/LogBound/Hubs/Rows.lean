import SectionConjecture.LogBound.Hubs.Identity
import SectionConjecture.LogBound.Hubs.Separation

/-!
# Rows at the common receiver

At fixed arithmetic and cloud indices the application of
Corollary 23.5 (`cor:orduse`) in §23.7 supplies full row rank
with uniformly bounded right inverses. This file uses the actual
normalized log price, with its supremum over the common torus.
Different rows need share only the torus.
-/

open Filter Topology

namespace SectionConjecture.LogBound.Hubs

noncomputable section

open OAI.NumberTheory.Transcendence
open Schanuel.ThermalPrice PadicSchanuel.LocalWeights
open Tensor Tensor.Flat UltrametricAbsoluteValue
open scoped Matrix

open UnitGrid Schanuel.Presentation

/-- One matched matrix on the common cover. Its format, placements
and parameter stay fixed as the hub moves. -/
structure Row (p b : ℕ) [Fact p.Prime] where
  D : Type
  X : Type
  [rows : Fintype D]
  [columns : Fintype X]
  [hasRow : Nonempty D]
  [hasColumn : Nonempty X]
  [dec : DecidableEq D]
  θ : ℝ
  P : NonarchimedeanPrice ℂ_[p] θ
  side : Side
  cloud : Layout Plane X
  T : Torus p b → Matrix D X ℂ_[p]
  approx : Approximable T
  cont : UniformContinuous fun z => vec (T z)
  B : ℝ
  pos : 0 < B
  bound : ∀ z, EntrywiseNormBound (T z) B
  inverse : ∀ z, ∃ R : Matrix X D ℂ_[p], T z * R = 1 ∧ EntrywiseNormBound R B

attribute [instance] Row.rows Row.columns Row.hasRow Row.hasColumn Row.dec

namespace Row

variable {p b : ℕ} [Fact p.Prime] (r : Row p b) {C ε : ℝ}

/-- Value after the hub shift. -/
def value (z : Torus p b) : ℝ → ℝ := normalized r.P r.side r.cloud (r.T z)

/-- Best value at a fixed hub position. -/
def best (h : ℝ) : ℝ := ⨆ z, r.value z h

/-- Bound on the whole torus and all nonnegative positions. -/
def Bounded (C : ℝ) : Prop := ∀ z h, 0 ≤ h → r.value z h ∈ Set.Icc (-C) C

theorem bounded : ∃ C, r.Bounded C := by
  obtain ⟨C, hc⟩ := normalized_bounds (D := r.D) r.P r.side r.cloud r.B
  refine ⟨C, fun z => ?_⟩
  obtain ⟨R, he, hr⟩ := r.inverse z
  exact hc _ R (r.bound z) hr he

theorem ne_zero (z : Torus p b) : vec (r.T z) ≠ 0 := by
  obtain ⟨_, he, _⟩ := r.inverse z
  exact vec_ne_zero_of_inverse he

theorem decreasing (z : Torus p b) : Antitone (r.value z) :=
  normalized_antitone r.P r.side r.cloud (r.ne_zero z)

/-- At each finite position the supremum is finite. -/
theorem upper (h : ℝ) : BddAbove (Set.range fun z => r.value z h) := by
  obtain ⟨c, hc⟩ := fixed_bound r.P r.cloud (.atom (r.side.hub h) r.D) r.B
  refine ⟨c - h * Real.log (Fintype.card r.D), ?_⟩
  rintro _ ⟨z, rfl⟩
  have ht := hc _ (r.bound z)
  rw [price_eq_exp r.P r.side r.cloud (r.ne_zero z), Real.exp_le_exp] at ht
  exact le_sub_iff_add_le.mpr ht

theorem le_best (z : Torus p b) (h : ℝ) : r.value z h ≤ r.best h :=
  le_ciSup (r.upper h) z

theorem best_decreasing : Antitone r.best :=
  fun a _ hab => ciSup_mono (r.upper a) fun z => r.decreasing z hab

/-- A concrete reading, with the bound chosen in common for all
members of a finite list. -/
def reading (hc : r.Bounded C) : Reading (Torus p b) C where
  target := r.best
  value := r.value
  bounded h hh := by
    let z : Torus p b := fun _ => ⟨1, norm_one⟩
    have : Nonempty (Torus p b) := ⟨z⟩
    exact ⟨(hc z h hh).1.trans (r.le_best z h), ciSup_le fun w => (hc w h hh).2⟩
  decreasing z := (r.decreasing z).antitoneOn _

/-- The probes for this row have a common degree slope over
all positions. -/
theorem separated (hc : r.Bounded C) (hε : 0 < ε) :
    ∃ D, Separated (r.reading hc) ε D := by
  apply approximable_separated r.P r.cloud r.T r.approx r.cont r.pos r.inverse _ _ hε
  · intro h _
    exact ⟨.atom (r.side.hub h) r.D, h * Real.log (Fintype.card r.D),
      fun z => price_eq_exp r.P r.side r.cloud (r.ne_zero z) h⟩
  · intro h _ e he
    have : Nonempty (Torus p b) := ⟨fun _ => ⟨1, norm_one⟩⟩
    obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (f := fun z => r.value z h)
      (sub_lt_self (r.best h) he)
    exact ⟨x, sub_le_iff_le_add.mp hx.le⟩

end Row

end
end SectionConjecture.LogBound.Hubs
