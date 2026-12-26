import SectionConjecture.LogBound.KummerPanel.FrameAction
import SectionConjecture.LogBound.KummerPanel.ComposeRoot

/-!
# All rotated roots from the positive turn

Start with the reference comparison at β and the action of one
positive root of unity on the first fibre. Iterate on the first
chart and change the two frames simultaneously on the right.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open PeriodLemmas.Kummer Matrix

variable {H : Hall} {B G : Type} [CommRing B] [Group G]
  {D : Tab H.A} {f : B →+* D.L} {E : Tab H.A} {g : B →+* E.L}
  {x : H.Pt} {P Q : EtRoot H.A} {β ζ : ℂ}

theorem hall_smooth (H : Hall) : Algebra.Smooth ℚ H.A := by
  have : Algebra.FormallyEtale ℚ H.E := .of_isSeparable ..
  have : Algebra.FinitePresentation ℚ H.E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale ℚ H.E := .mk
  exact .comp ℚ H.E H.A

attribute [local instance] hall_smooth

section Action

variable (T : Torsor H.A G) (p : Sol (H.port x).rv T.A)

theorem frame_one : frames (F := T) p 1 = p := by
  rw [frames_apply, map_one]
  rfl

theorem frame_mul (a b : G) :
    frames (F := T) p (a * b) = (frames (F := T) p a).comp (T.act b) := by
  rw [frames_apply, frames_apply, map_mul]
  rfl

end Action

section Iterate

variable [Finite G] (F : Torsor B G) (hd : D.Healed f F) (he : E.Healed g F)
  (s : Sol (H.port x).rv (Fibre D f F)) (t : Sol (H.port x).rv (Fibre E g F))

local notation "U" => fibreTorsor D f F hd
local notation "V" => fibreTorsor E g F he

/-- A single turn determines every rotated comparison on the full
torsors of frames. -/
theorem Related.iterate (hp : P.t = 1) (hb : IsUnit β) (r : G)
    (h : Related D f D f (H.port x).rv P ζ s.toRingHom (frames (F := U) s r).toRingHom)
    (h' : Related D f E g (H.port x).rv Q β s.toRingHom t.toRingHom)
    (n : ℕ) (k : G) (hz : IsUnit ζ) :
    Related D f E g (H.port x).rv Q (β * ζ ^ n)
      (frames (F := U) s k).toRingHom (frames (F := V) t (r ^ n * k)).toRingHom := by
  have turns (i : ℕ) : Related D f E g (H.port x).rv Q (β * ζ ^ i)
      s.toRingHom (frames (F := V) t (r ^ i)).toRingHom := by
    induction i with
    | zero => rw [pow_zero, mul_one, pow_zero, frame_one (x := x) V t]; exact h'
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, pow_succ, frame_mul (x := x) V t]
      apply Related.rotate hd hp (hb.mul (hz.pow i)) h
      rw [frames_apply (x := x) (F := U) s]
      exact Related.act F hd he (s := s) (t := frames (F := V) t (r ^ i)) ih r
  rw [frame_mul (x := x) V t, frames_apply (x := x) (F := U) s]
  exact Related.act F hd he (s := s) (t := frames (F := V) t (r ^ n)) (turns n) k

end Iterate

end SectionConjecture.LogBound.KummerPanel
