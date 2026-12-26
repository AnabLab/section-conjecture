import SectionConjecture.LogBound.KummerPanel.GenericPoint
import SectionConjecture.LogBound.KummerPanel.TransferHealing
import SectionConjecture.LogBound.KummerPanel.SectorMark
import SectionConjecture.LogBound.KummerPanel.Normalized

/-!
# Finite-level comparison from a sector of the original frame torsor

The first map has constant multiplier. Read its sector on the
original cover and move every frame to the second normalized chart
at the root selected by the logarithm. This determines the quotient
along every étale path of the marked base.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Puiseux
open PeriodLemmas.Kummer Matrix LaurentSeries

attribute [local instance] hall_smooth

def order (b : ℕ) : ℕ+ := ⟨2 ^ b, by positivity⟩

variable {H : Hall} {B : Type} [CommRing B]
  {n : Type} [Fintype n] [DecidableEq n] {b : ℕ} {N : Matrix n n (ZMod (2 ^ b))}
  (hn : N * N = 0) (F : Torsor B (GL n (ZMod (2 ^ b))))

theorem rotation_order : rotation hn 1 ^ (order b : ℕ) = 1 := by
  have h (i : ℕ) : (rotation hn 1 ^ i).val = 1 - (i : ZMod (2 ^ b)) • N := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Units.val_mul, ih]
      simp only [rotation, map_one, one_smul, mul_sub, sub_mul, mul_one, one_mul,
        Matrix.smul_mul, hn, smul_zero, sub_zero, Nat.cast_succ, add_smul, sub_sub]
  apply Units.ext
  rw [h, show (order b : ℕ) = 2 ^ b from rfl, ZMod.natCast_self, zero_smul, sub_zero]
  rfl

theorem primitive_turn (b : ℕ) : q (1 / (order b : ℕ)) = twist 2 b 1 := by
  rw [twist_one, fraction, q, show (order b : ℕ) = 2 ^ b from rfl, Nat.cast_pow,
    Nat.cast_ofNat, ← mul_div_assoc, mul_one]
  rfl

variable {φ : B →+* ℂ⸨X⸩} (a : CuspFrame φ F (rotation hn 1))

/-- Both normalized torsors with their marked reference frames.
The first Laurent frame sums to the sector of the original torsor,
and the second is related at the distinguished root of y. -/
structure Panel (D : Tab H.A) (f : B →+* D.L) (E : Tab H.A) (g : B →+* E.L)
    (y : H.Aˣ) (z : C(H.Mark, ℂ)) where
  first : D.Healed f F
  second : E.Healed g F
  u : ∀ t : H.Mark, Sol (H.port (H.loc t)).rv (Fibre D f F)
  v : ∀ t : H.Mark, Sol (H.port (H.loc t)).rv (Fibre E g F)
  sector : ∀ t, ∃ l : F →+* ℂ⸨X⸩,
    Specializes D f (D.jet (H.port (H.loc t)).rv 1) (u t).toRingHom l ∧
    Sheet l (order b) (fun w => (a.frame w).toRingHom)
  compatible : ∀ t, Related D f E g (H.port (H.loc t)).rv (cover 2 y b)
    (fraction 2 b (z t)) (u t).toRingHom (v t).toRingHom
  transport : ∀ (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t))
    (X : Matrix n n (ZMod (2 ^ b))),
    quotient N ((motion r (fibreTorsor E g F second) v).val * X *
      ((motion r (fibreTorsor D f F first) u)⁻¹).val) =
      ((intTr (y := y) (z := z) s t r).val.map (PadicInt.toZModPow b)) *ᵥ quotient N X

variable {D E : Tab H.A} {f : B →+* D.L} {g : B →+* E.L}

local notation "d₀" => (D.pow (order b))
local notation "f₀" => (RingHom.comp (D.toPow (order b)) f)

/-- The full comparison needs one analytic input on the first map.
The unit on the second map is allowed to vary over the whole base. -/
theorem panel_of_sector {c : H.A} {y : H.Aˣ} {z : C(H.Mark, ℂ)}
    (hz : ∀ t, Complex.exp (z t) = H.eval t y)
    (constant : ∀ x : H.Pt, (D.mer x.toRingHom 1).comp f = φ)
    (left : Pulls d₀ f₀ d₀ f₀ c 1 (2 ^ b))
    (both : Pulls d₀ f₀ E g c y (2 ^ b)) :
    Nonempty (Panel hn F a d₀ f₀ E g y z) := by
  obtain ⟨x, hx⟩ := hall_point H
  have h : CuspFrame ((D.mer x.toRingHom 1).comp f) F (rotation hn 1) := by rw [constant]; exact a
  have hd := h.healed hx (order b) (rotation_order hn)
  have he := Pulls.heal (Q := cover 2 y b) both hd
  have jet (t : H.Mark) (w : B) :
      (d₀).mer (H.port (H.loc t)).rv 1 (f₀ w) = expand (order b) (φ w) := by
    rw [port_rv, ← constant (H.loc t), RingHom.comp_apply, RingHom.comp_apply, D.mer_expand, mul_one]
    exact RingHom.congr_fun (D.mer_pow (H.loc t).toRingHom (order b) 1) (f w)
      |>.trans (by rw [one_mul])
  choose u l hl hs using fun t => a.mark hd (jet t)
  have turn (t : H.Mark) := a.rotation hd (P := cover 2 (1 : H.Aˣ) b) rfl (hl t) (hs t)
  have tr (t : H.Mark) : Related d₀ f₀ d₀ f₀ (H.port (H.loc t)).rv (cover 2 (1 : H.Aˣ) b)
      (twist 2 b 1) (u t).toRingHom
      (frames (F := fibreTorsor d₀ f₀ F hd) (u t) (rotation hn 1)).toRingHom := by
    rw [frames_apply (x := H.loc t) (F := fibreTorsor d₀ f₀ F hd) (u t) (rotation hn 1),
      ← primitive_turn]
    exact turn t
  obtain ⟨v, hv, hq⟩ := exists_quotient hn F hd u hz left both tr he
  exact ⟨hd, he, u, v, fun t => ⟨l t, hl t, hs t⟩, hv, hq⟩

end SectionConjecture.LogBound.KummerPanel
