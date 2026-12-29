import SectionConjecture.LogBound.ScalarSteps.CalendarLoops
import SectionConjecture.LogBound.ScalarSteps.DomeLoops

/-!
# Measured scalar loops on a common cast

For the full flags of trcal 449–475 and pojunction 146–201, the binary
register and the period arena can use exactly the same states. The band
fixes the radius before the tolerance is chosen. After recentering, one
cast serves all four menus at the prescribed source signal scale.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.ScalarSteps

open OAI.NumberTheory.Transcendence Schanuel
open Circuit CAT Filter Topology
open PadicSchanuel Polylogarithm Matrix

local instance binaryDigit : PeriodBounds.Digit := ⟨2, Nat.prime_two⟩

section

local instance binaryAlphabet (X : Type) [PeriodBounds.Alphabet X] : Alphabet X :=
  ⟨PeriodBounds.Alphabet.card (X := X)⟩

/-- At the binary digit a Schanuel register already has the metric,
interpolation and gates needed for the period estimates. -/
abbrev binaryArena (A : StateSpace) : PeriodBounds.Arena where
  S := A.S
  alphabet x := ⟨(A.alphabet x).card⟩
  anchor X _ := A.anchor X
  dist_anchor_sq X _ := A.dist_anchor_sq X
  anchor_prod X Y _ _ := A.anchor_prod X Y
  run_anchor e := A.run_anchor e
  healthy l := A.healthy l
  read f := A.read f
  dist_read_sq f := A.dist_read_sq f
  read_zero f := A.read_zero f
  read_id X _ := A.read_id X
  read_pair f g := A.read_pair f g
  run_read e f := A.run_read e f
  dist_read_of_refines h := A.dist_read_of_refines h
  flipPair := A.flipPair
  isometry_flipPair n := A.isometry_flipPair n
  wMap_flipPair n := A.wMap_flipPair n
  flipPair_pack n x z := A.flipPair_pack n x z
  tendsto_flipPair_iff x := A.tendsto_flipPair_iff x

/-- The translation tests are unchanged in the binary arena. -/
theorem binary_caps {A : StateSpace} {X : Type} [AddCommGroup X]
    {l u : ℝ} {x : A X} (hx : StateSpace.Caps l u x) :
    PeriodBounds.Arena.Caps (A := binaryArena A) l u x := by
  refine ⟨hx.ordered, ?_, ?_⟩
  · intro Y _ _ f
    exact hx.lower (fun x => Equiv.subRight (f x))
  · intro Y _ f
    exact hx.upper f

end

open PeriodBounds HodgeBounds Arena

local instance registerAlphabet {b : ℕ} {I : Type} [Fintype I] :
    PeriodBounds.Alphabet (ComplexDigits b I) :=
  ⟨Schanuel.Alphabet.card (X := ComplexDigits b I)⟩

/-- The band fixes a width coefficient and a radius independent of the
accuracy, the scalar endpoints and the choice of recovery orders. -/
theorem calendar_parameters (s : Shape) (R : ℕ) :
    ∃ D B : ℝ, 0 ≤ D ∧ 0 < B ∧ 2 * √D < √2 * B ∧
      ∀ᶠ k : ℝ in atTop,
        Schanuel.width (ComplexDigits (WeightCut.band R k) s.Wire) ≤ D * Real.log k := by
  let D : ℝ := Nat.card s.Wire * (2 * (2 * (R : ℝ) + 1))
  have hs : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two
  refine ⟨D, 2 * √D + 1, by unfold D; positivity, by positivity, ?_, ?_⟩
  · exact (lt_add_one _).trans_le (le_mul_of_one_le_left (by positivity) hs.le)
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (WeightCut.band_tendsto R).eventually (gt_mem_nhds (lt_add_one _))] with k hk hb
  have h := (div_lt_iff₀ (Real.log_pos hk)).mp hb
  rw [ComplexDigits.width_eq]
  calc
    _ = (Nat.card s.Wire : ℝ) * (2 * ((WeightCut.band R k : ℝ) * Real.log 2)) := by ring
    _ ≤ (Nat.card s.Wire : ℝ) * (2 * ((2 * (R : ℝ) + 1) * Real.log k)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.le (by norm_num)) (by positivity)
    _ = _ := by unfold D; ring

variable [Arena.Facts] {A : Schanuel.StateSpace} (G : Glow (binaryArena A))
  {s : Shape} {c : s.Code} {j : s.Q} {b : ℕ} {l : s.Label c j (2 ^ b)}
  {w ε k D J τ B : ℝ} {x y : A (ComplexDigits b s.Wire)}

/-- Recenter a measured loop in the binary arena. The radius is chosen
from the width of the register, independently of the tolerance and label. -/
theorem CalendarLoop.recenter (h : CalendarLoop w ε x y l)
    (hx : Schanuel.StateSpace.Caps 0 1 x) (hy : Schanuel.StateSpace.Caps 0 1 y)
    (hw : 0 < w) (hk : 1 < k) (width : Schanuel.width (ComplexDigits b s.Wire) ≤ D * Real.log k)
    (hJ : 0 ≤ J) (room : 2 * √D < √2 * B)
    (small : ε / √w < √2 * √(Real.log k) * (τ / 2)) :
    ∃ (δ L : ℝ) (f : C(Circle, G (ComplexDigits b s.Wire))),
      δ < √2 * √(Real.log k) * (τ / 2) ∧ L < √2 * √(Real.log k) * B ∧
      dist (wCenter f) (thaw G J y) ≤ δ ∧ (∀ t, dist (f t) (thaw G J x) ≤ L) ∧
      ∀ t ∈ l.good, dist (f t) (run (ComplexDigits.dual (l.jump t)) (thaw G J x)) ≤ δ := by
  obtain ⟨f, cap, centre, exit⟩ := h
  have hc := fun z => binary_caps (cap z)
  obtain ⟨v, hv, values⟩ := thaw_loop G hJ f hc
  refine ⟨ε / √w, 2 * 1 * √D * √(Real.log k), v, small, ?_, ?_, ?_, ?_⟩
  · rw [mul_one]
    exact (mul_lt_mul_of_pos_right room (Real.sqrt_pos.mpr (Real.log_pos hk))).trans_eq (by ring)
  · rw [hv, dist_thaw G hJ (caps_wCenter f hc) (binary_caps hy)]
    exact ((lt_div_iff₀' (Real.sqrt_pos.mpr hw)).mpr centre).le
  · intro t
    rw [values, dist_thaw G hJ (hc t) (binary_caps hx)]
    exact cap_radius hk width (hc t) (binary_caps hx)
  · intro t ht
    have add : ∀ u v, ComplexDigits.dual (l.jump t) (u + v) =
        ComplexDigits.dual (l.jump t) u + ComplexDigits.dual (l.jump t) v :=
      (ComplexDigits.act _).map_add
    rw [values, thaw_jump G hJ _ add (binary_caps hx) (hc t)]
    exact ((lt_div_iff₀' (Real.sqrt_pos.mpr hw)).mpr (exit t ht)).le

open Presentation RecoveryOrders

variable [OperatorBounds] [Stabilize.{1,1}]
  {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  {r : RecoveryOrders G F S} [∀ R, WSpace (Dome F.C S R)]

/-- A common cast for all four pairs of measured full flags. The good set
and each page permutation come from the original return label. Distances
are now in the source signal units of trcal 449–475 and pojunction 163–201. -/
theorem calendar_cast (hot : r.Hot) (hk : 1 < F.k) (hτ : 0 < τ)
    (width : Schanuel.width (ComplexDigits b s.Wire) ≤ D * Real.log F.k)
    (hJ : 0 ≤ J) (room : 2 * √D < √2 * B)
    (weight : w = (Real.log F.k)⁻¹)
    (u : Bool → A (ComplexDigits b s.Wire))
    (cap : ∀ a, Schanuel.StateSpace.Caps 0 1 (u a))
    (v : Bool → ∀ q : r.Cast, Dome F.C S (F.page q.n (ComplexDigits b s.Wire)))
    (hv : ∀ a, r.season.Plays (thaw G J (u a)) (v a))
    (menu : Bool → Bool → Finset (s.Label c j (2 ^ b)))
    (loops : ∀ a a', ∀ l ∈ menu a a', CalendarLoop w (τ / 2) (u a) (u a') l) :
    ∀ᶠ q : r.Cast in r.season.L, ∀ a a', ∀ l ∈ menu a a',
      ∃ f : C(Circle, Dome F.C S (F.page q.n (ComplexDigits b s.Wire))),
        dist (wCenter f) (v a' q) ≤ signal F.k q.n * τ / 2 ∧
        (∀ z, dist (f z) (v a q) ≤ signal F.k q.n * B) ∧ ∀ z ∈ l.good,
          dist (f z).val.cell
            (run (MatrixIso.perm fun i => pageAction F q.n ComplexDigits.dual i (l.jump z))
              (v a q).val.cell) ≤ signal F.k q.n * τ / 2 := by
  refine cast_menu hot (fun a => thaw G J (u a)) v hv ComplexDigits.dual menu ?_
  intro a a' l hl
  have hlog := Real.log_pos hk
  refine (loops a a' l hl).recenter G (cap a) (cap a') (by rw [weight]; positivity)
    hk width hJ room ?_
  rw [weight, Real.sqrt_inv, div_inv_eq_mul, mul_comm (τ / 2), mul_assoc]
  exact lt_mul_of_one_lt_left (by positivity) Real.one_lt_sqrt_two

end SectionConjecture.LogBound.ScalarSteps
