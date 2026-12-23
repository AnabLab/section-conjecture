import SectionConjecture.LogBound.WindowPrice.Reading

/-!
# A limit of the internal price suffices for both signed volumes

Lemma 22.2 (`lem:pivot`), equation (22.2) `eq:tworows`.
Once the difference has a real limit, the only separate limit
needed is that of the internal price. This is the sign treated
by the complex trace bound in Lemma 22.4.
-/

open Matrix

namespace SectionConjecture.LogBound.WindowPrice

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.ShiftedLattice
open OAI.Analysis Filter Topology
open scoped Classical

open Output Output.Family Scored

variable {ι α : Type} {W : Env ι} {R : Reg ι} {u v : Term α}

variable {p : ℝ}

/-- The row count has two output blocks even for terms without equations. -/
theorem weight_pos (u v : Term α) (hp : 0 < p) : 0 < weight u v p :=
  mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hp

namespace Reading

variable [Presentation.Sound] (a : Reading u v p) (q : ℝ)

/-- The scored positive program at its actual threshold. -/
def plus := (strike a.S q).plus a.L a.block

/-- The scored negative program uses just the internal gates. -/
def minus := (strike a.S q).minus

/-- The signed increase is the limit of differences on the same cloud. -/
theorem difference :
    Tendsto (fun i => weight u v p * (a.plus q i - a.minus q i)) a.W.U
      (𝓝 (a.increment q)) := by
  have h := (strike a.S q).tendsto a.L a.block p _ (a.image q).symm
  rw [weight_bump] at h
  exact h

/-- A separate limit for the internal program suffices for the positive program. -/
theorem positive_of_negative (hp : 0 < p) {b : ℝ}
    (hb : Tendsto (a.minus q) a.W.U (𝓝 b)) :
    Tendsto (a.plus q) a.W.U (𝓝 (a.increment q / weight u v p + b)) := by
  have h := ((a.difference q).div_const (weight u v p)).add hb
  exact h.congr fun i => by
    rw [mul_div_cancel_left₀ _ (weight_pos u v hp).ne', sub_add_cancel]

/-- Real price of the full scored program. -/
def positive : ℝ := (strike a.S q).positive a.L a.block

/-- Real price of the internal program. -/
def negative : ℝ := (strike a.S q).negative

/-- Read both prices from their actual limits. -/
theorem prices {b f : ℝ} (hb : Tendsto (a.minus q) a.W.U (𝓝 b))
    (hf : Tendsto (a.plus q) a.W.U (𝓝 f)) : a.negative q = b ∧ a.positive q = f := by
  change (trim a.W.U (a.minus q)).toReal = b ∧ (trim a.W.U (a.plus q)).toReal = f
  rw [trim_tendsto_iff.mpr hb, trim_tendsto_iff.mpr hf, RealGerm.toReal_ofReal,
    RealGerm.toReal_ofReal]
  exact ⟨rfl, rfl⟩

/-- The real signed identity (22.2) at the prescribed threshold. -/
theorem formula (hp : 0 < p) {b : ℝ} (hb : Tendsto (a.minus q) a.W.U (𝓝 b)) :
    a.increment q = weight u v p * (a.positive q - a.negative q) := by
  obtain ⟨hm, hf⟩ := a.prices q hb (a.positive_of_negative q hp hb)
  rw [hm, hf, add_sub_cancel_right, mul_div_cancel₀ _ (weight_pos u v hp).ne']

/-- The exact internal hypothesis needed for the sign formula. -/
def Converges : Prop := Tendsto (a.minus q) a.W.U (𝓝 (a.negative q))

/-- Control of the internal program implies the real limit required in (22.2). -/
theorem converges_of_control {k r E : ℝ}
    (h : ∀ᶠ i in a.W.U, ((strike a.S q).T i).internal.Control (a.W.bell i) k r E) :
    a.Converges q :=
  ((strike a.S q).negative_limit h).1

/-- Existence of any real limit suffices, with no prescribed value. -/
theorem converges_of_limit {b : ℝ} (hb : Tendsto (a.minus q) a.W.U (𝓝 b)) :
    a.Converges q := by
  have e : a.negative q = b := by
    change (trim a.W.U (a.minus q)).toReal = b
    rw [trim_tendsto_iff.mpr hb, RealGerm.toReal_ofReal]
  rw [Converges, e]
  exact hb

end Reading


end
end SectionConjecture.LogBound.WindowPrice
