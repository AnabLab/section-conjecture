import SectionConjecture.LogBound.FlagMetric.Projection

/-!
# Transfer of the finite reading formulas

Lemma 15.2 (`lem:source`). Time and length in these formulas are
in the original units, before division by the cap width.
-/

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Nonstandard Grid Wire Wire.Register
open scoped Alphabet

namespace SectionConjecture.LogBound.FlagMetric

noncomputable section

/-- Unnormalized reading in the internal arena. -/
def score [M : World] [Arith M] {a : ★ Arena} {A : Wire}
    (t : Temp) (x y : A.Register a) : ★ ℝ :=
  rd (cold a t A) y ^ 2 - rd x y ^ 2

/-- The metric and projection identities needed on the varying
registers of §15. -/
class Rules (M : World) [Arith M] : Prop extends ProjectionRules M where
  append_cold {A B C : Wire} (a : ★ Arena) (t : Temp) (e : Chart A B C) :
    append t e (cold a t A) = cold a t B
  append_dist {a : ★ Arena} {A B C : Wire} (t : Temp) (e : Chart A B C)
      (q r : A.Register a) : rd (append t e q) (append t e r) ^ 2 = rd q r ^ 2
  append_temp {a : ★ Arena} {A B C : Wire} (t : Temp) (e : Chart A B C) (q : A.Register a) :
    temp t (append t e q) = temp t q
  shift_temp {a : ★ Arena} {A : Wire} (t : Temp) (x : A.Register a) (s : ★ ℝ) :
    temp t (x.shift s) = temp t x + s * A.cost
  shift_sq {a : ★ Arena} {A : Wire} (t : Temp) (x y : A.Register a) (s u : ★ ℝ) :
    rd (x.shift s) (y.shift u) ^ 2 =
      rd x y ^ 2 + 2 * (s - u) * (temp t x - temp t y) + (s - u) ^ 2 * A.cost
  shift_zero {a : ★ Arena} {A : Wire} (x : A.Register a) : x.shift 0 = x
  full {a : ★ Arena} {A : Wire} (t : Temp) (x y : A.Register a) (s : ★ ℝ) :
    score t x (y.shift s) = score t x y + 2 * s * temp t x
  raise {a : ★ Arena} {A B C : Wire} (t : Temp) (e : Chart A B C)
      (x : B.Register a) (q : A.Register a) {s : ★ ℝ} : 0 ≤ s →
    score t x (append t e q) + 2 * s * temp t (e.left x) ≤
      score t x (append t e (q.shift s))
  grade {a : ★ Arena} {A B C : Wire} (t : Temp) (e : Chart A B C)
      (x : B.Register a) (q : A.Register a) :
    score t x (append t e q) ≤ score t (e.left x) q

attribute [local instance] Arena.Facts.holds

open Arena DigitWindows.PairedData in
/-- All the rules hold on the same cofinal family of worlds. -/
theorem Rules.event : ∀ᵂ M, Rules M := by
  eventually M =>
  refine' { toProjectionRules := ‡ProjectionRules.event, .. }
  all_goals try unfold score
  all_goals transfer
  · intro A B C a t e
    exact attach_cold a e t.l
  · intro a A B C t e q r
    exact sq_attach e t.l q r
  · intro a A B C t e q
    rw [attach, length_run, length_pack, length_anchor, width_congr e, width_prod]
    ring
  · intro a A t x s
    rw [length_shift, width_eq]
    ring
  · intro a A t x y s u
    rw [sq_shift, width_eq]
    ring
  · intro a A x
    exact a.shift_zero x
  · intro a A t x y s
    exact gain_shift t.l x y s
  · intro a A B C t e x q s hs
    exact gain_attach_shift e t.l x q hs
  · intro a A B C t e x q
    exact gain_attach_grade e t.l x q

end
end SectionConjecture.LogBound.FlagMetric
