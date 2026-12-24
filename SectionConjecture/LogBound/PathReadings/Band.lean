import SectionConjecture.LogBound.PathReadings.Observed
import SectionConjecture.LogBound.PathCoordinates.Twist

/-!
# From the nominated roots to the actual short frame

Lemmas 14.1 and 20.2. Compute the change on any band using
the nominated long path and the chosen arc marking.
-/

namespace SectionConjecture.LogBound.PathReadings

noncomputable section

open Marking PathCoordinates PathLifts ShortTranslations
variable {A : Type} [AddCommGroup A] {h d n b j m W : ℕ} {y : A}
  {a : Mark h (2 ^ (j + m)) y} {B : Marking.Basis h n A} {x z : A}
  (hc : Reading j m a B x z) (r : Mark h (2 ^ (j + m)) y)
  {s : A} (hr : (2 ^ j : ℕ) • r.root = s + z)
  (e : 2 ^ (j + m) = W * 2 ^ b) (hw : W ≠ 0)

/-- The path frame on the requested band. The upper level
and the marked short level need not be equal. -/
def band (a r : Mark h (2 ^ (j + m)) y)
    (e : 2 ^ (j + m) = W * 2 ^ b) (hw : W ≠ 0)
    (χ : (ZMod (2 ^ b))ˣ) (w : ℕ) : ShortTranslations.Frame h b :=
  (cut a e hw (by positivity)).frame (cut r e hw (by positivity)) χ w

include hc hr

/-- A common extra summand for the two short roots cancels
before reading the shift. -/
theorem compatible (χ : (ZMod (2 ^ b))ˣ) (w : ℕ) :
    FlagChanges.Offset B x s (band a r e hw χ w).c :=
  projected a r e hw (AddMonoidHom.id A) B x s z (M := 2 ^ j) hc.root hr hc.cycles

/-- Apply (12.4) on the short register, with its chosen basis.
The band is allowed to run beyond the short cut. -/
theorem agreement (χ : (ZMod (2 ^ b))ˣ) (w : ℕ)
    (hn : n = 2 ^ m) (ν : Request h d) (hs : x = s + B.map (reduce n fun i => ν.exp i)) :
    Agrees m ν (band a r e hw χ w).c :=
  FlagChanges.agreement (compatible hc r hr e hw χ w) hs hn.symm.dvd

end
end SectionConjecture.LogBound.PathReadings
