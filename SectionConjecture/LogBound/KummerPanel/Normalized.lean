import SectionConjecture.LogBound.KummerPanel.IterateRoot

/-!
# The Kummer quotient on normalized finite frames

Trmark 190–211 and 306–399. The inputs on the markings are one
positive turn on the first chart and agreement at the root exp(z/m)
of the unit y. All arithmetic paths are allowed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open PeriodLemmas.Kummer Matrix

attribute [local instance] hall_smooth

variable {H : Hall} {B : Type} [CommRing B]
  {D : Tab H.A} {f : B →+* D.L} {E : Tab H.A} {g : B →+* E.L}
  {n : Type} [Fintype n] [DecidableEq n] {b : ℕ} {N : Matrix n n (ZMod (2 ^ b))}
  (hn : N * N = 0) (F : Torsor B (GL n (ZMod (2 ^ b))))
  (hd : D.Healed f F) (he : E.Healed g F)

local notation "U" => fibreTorsor D f F hd
local notation "V" => fibreTorsor E g F he
local notation "μb" => cover 2 (1 : H.Aˣ) b

theorem Related.dyadic {x : H.Pt} {Q : EtRoot H.A} {β : ℂ}
    (s : Sol (H.port x).rv (Fibre D f F)) (t : Sol (H.port x).rv (Fibre E g F))
    (hb : IsUnit β)
    (turn : Related D f D f (H.port x).rv μb (twist 2 b 1) s.toRingHom
      (frames (F := U) s (rotation hn 1)).toRingHom)
    (base : Related D f E g (H.port x).rv Q β s.toRingHom t.toRingHom)
    (k : ℤ_[2]) (a : GL n (ZMod (2 ^ b))) :
    Related D f E g (H.port x).rv Q (β * twist 2 b k)
      (frames (F := U) s a).toRingHom (frames (F := V) t (rotation hn k * a)).toRingHom := by
  rw [rotation_pow hn k, twist, ← twist_one]
  exact Related.iterate (x := x) F hd he s t rfl hb (rotation hn 1) turn base _ a
    (by rw [twist_one]; exact isUnit_iff_ne_zero.mpr (fraction_ne 2 b tau))

variable (u : ∀ a : H.Mark, Sol (H.port (H.loc a)).rv (Fibre D f F))
  (v : ∀ a : H.Mark, Sol (H.port (H.loc a)).rv (Fibre E g F))

/-- The finite quotient in the normalized zero fibres, computed
from one turn and the two marked reference specializations. -/
theorem quotient_of_turn {c : H.A} {y : H.Aˣ} {z : C(H.Mark, ℂ)}
    (hz : ∀ a, Complex.exp (z a) = H.eval a y)
    (left : Pulls D f D f c 1 (2 ^ b)) (both : Pulls D f E g c y (2 ^ b))
    (turn : ∀ a, Related D f D f (H.port (H.loc a)).rv μb (twist 2 b 1) (u a).toRingHom
      (frames (F := U) (u a) (rotation hn 1)).toRingHom)
    (base : ∀ a, Related D f E g (H.port (H.loc a)).rv (cover 2 y b) (fraction 2 b (z a))
      (u a).toRingHom (v a).toRingHom)
    {s t : H.Mark} (r : H.Route (H.loc s) (H.loc t)) (X : Matrix n n (ZMod (2 ^ b))) :
    quotient N ((motion r V v).val * X * ((motion r U u)⁻¹).val) =
      ((intTr (y := y) (z := z) s t r).val.map (PadicInt.toZModPow b)) *ᵥ quotient N X := by
  obtain ⟨φ, hφ⟩ := Pulls.rootMap (Q := μb) left hd
  obtain ⟨ψ, hψ⟩ := Pulls.rootMap (Q := cover 2 y b) both hd
  refine quotient_of_fibres r hn U V u v hz φ ψ ?_ ?_ X
  · intro a k i
    apply Related.reads hd hφ
    have h := Related.dyadic hn F hd hd (u a) (u a) isUnit_one (turn a)
      (Related.one (P := μb) hd rfl (u a)) k i
    rwa [one_mul] at h
  · intro a k i
    apply Related.reads hd hψ
    exact Related.dyadic hn F hd he (u a) (v a) (isUnit_iff_ne_zero.mpr (fraction_ne 2 b (z a)))
      (turn a) (base a) k i

include hd in
/-- The reference frame on the second chart exists and is uniquely
specified by the distinguished root, with no analytic choices. -/
theorem Pulls.reference {c : H.A} {Q : EtRoot H.A}
    (h : Pulls D f E g c Q.t Q.n) {x : H.Pt} {β : ℂ}
    (hb : β ^ Q.n = (H.port x).rv Q.t)
    (s : Sol (H.port x).rv (Fibre D f F)) :
    ∃! t : Sol (H.port x).rv (Fibre E g F),
      Related D f E g (H.port x).rv Q β s.toRingHom t.toRingHom := by
  obtain ⟨φ, hφ⟩ := Pulls.rootMap (Q := Q) h hd
  obtain ⟨w, h₁, h₂⟩ := Sol.exists_tensor_pair (Q.lift _ β hb) s
  have hw : w (Algebra.TensorProduct.includeLeft (R := H.A) (S := H.A) Q.root) = β := by
    exact (DFunLike.congr_fun h₁ Q.root).trans (Q.lift_root _ _ _)
  have hw' := hφ.map w.toRingHom
  rw [show w.toRingHom.comp (algebraMap H.A _) = (H.port x).rv from RingHom.ext w.commutes,
    show w.toRingHom (Algebra.TensorProduct.includeLeft (S := H.A) (R := H.A) Q.root) = β
      from hw,
    show w.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom = s.toRingHom from
      congrArg Sol.toRingHom h₂] at hw'
  exact ⟨w.comp φ, hw', fun t ht => Related.unique (t' := w.comp φ) hd ht hw'⟩

/-- Given the single-turn calculation, choose the second marking
over the prescribed logarithm. This choice works for all paths. -/
theorem exists_quotient {c : H.A} {y : H.Aˣ} {z : C(H.Mark, ℂ)}
    (hz : ∀ a, Complex.exp (z a) = H.eval a y)
    (left : Pulls D f D f c 1 (2 ^ b)) (both : Pulls D f E g c y (2 ^ b))
    (turn : ∀ a, Related D f D f (H.port (H.loc a)).rv μb (twist 2 b 1) (u a).toRingHom
      (frames (F := U) (u a) (rotation hn 1)).toRingHom) (he : E.Healed g F) :
    ∃ v : ∀ a : H.Mark, Sol (H.port (H.loc a)).rv (Fibre E g F),
      (∀ a, Related D f E g (H.port (H.loc a)).rv (cover 2 y b) (fraction 2 b (z a))
        (u a).toRingHom (v a).toRingHom) ∧
      ∀ (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) (X : Matrix n n (ZMod (2 ^ b))),
        quotient N ((motion r (fibreTorsor E g F he) v).val * X * ((motion r U u)⁻¹).val) =
          ((intTr (y := y) (z := z) s t r).val.map (PadicInt.toZModPow b)) *ᵥ quotient N X := by
  have root (a : H.Mark) :
      fraction 2 b (z a) ^ (2 ^ b) = (H.port (H.loc a)).rv (y : H.A) :=
    (fraction_raise 2 b (z a)).trans (log_seat (hz a))
  choose v hv using fun a =>
    (Pulls.reference (Q := cover 2 y b) (x := H.loc a) F hd both (root a) (u a)).exists
  exact ⟨v, hv, fun _ _ => quotient_of_turn hn F hd he u v hz left both turn hv⟩

end SectionConjecture.LogBound.KummerPanel
