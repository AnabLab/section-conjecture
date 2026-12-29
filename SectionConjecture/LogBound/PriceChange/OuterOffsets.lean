import SectionConjecture.LogBound.PriceChange.OuterRoom

/-!
# Integral translations of the outer scalar markings

Trwindow 316–351 and trcal 449–495. With the common analytic generator, the
integer offsets of the nominated roots translate the ambient logarithms.
The same matrix acts on the measured alphabet and on the two flags.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PriceChange

open OAI.Analysis OAI.NumberTheory.Transcendence
open Schanuel Growth MovingFlags PeriodBounds HodgeBounds HodgeBounds.DiagramBounds
open HodgeBounds.FourierGates Construction BoundaryCosts ProductDisks ShiftedLattice Leakage
open Filter Circuit CAT Presentation Matrix PadicSchanuel Polylogarithm FourierFrames ScalarSteps
open TorusPaths TorusActions TorusCovariance RecoveryOrders
open TerminalBudget.Schedule
open OAI.AlgebraicGeometry.ZilberPink.Grid
open scoped Alphabet Topology

variable {s : Shape}

section Shifts

variable {N : ℕ} [NeZero N] {x : s.Q → ℂˣ}

/-- When the two markings have the same generator, an integral vector
specifying their relative roots gives the entire finite change of frame. -/
theorem between_of_integer_offsets (a b : Endpoint N x) (d : s.Q → ℤ)
    (generator : b.ζ = a.ζ) (roots : ∀ i, b.r i = a.r i * a.ζ ^ d i) :
    between (s := s) a b = GeneralLinearGroup.map (Int.castRingHom (ZMod N)) (s.trans d) := by
  have one : a.ζ ^ (1 : ZMod N).val = a.ζ := by
    simpa only [Nat.cast_one, pow_one, AddChar.zmodChar_apply] using
      AddChar.zmodChar_apply' a.primitive.pow_eq_one 1
  have ratio : a.ratio b = 1 := by
    apply Units.ext
    apply a.faithful
    rw [← a.generator b, generator, Units.val_one, one]
  have offsets : a.offsets b = Int.castRingHom (ZMod N) ∘ d := by
    funext i
    apply a.faithful
    apply mul_left_cancel (a := a.r i)
    rw [← a.root b, roots]
    congr 1
    have eq := (AddChar.zmodChar N a.primitive.pow_eq_one).map_zsmul_eq_zpow (d i) 1
    rw [zsmul_eq_mul, mul_one, AddChar.zmodChar_apply, AddChar.zmodChar_apply, one] at eq
    exact eq.symm
  rw [between, normalized, ratio, offsets, s.map_trans]
  simp

end Shifts

section Days

variable {N n : ℕ} [NeZero N] {v : Fin (n + 2) → ℕ → s.Q → ℂ}
  (f r : ∀ a j, Endpoint N (point (v a j)))

/-- For the analytic generator, the four outer changes of marking can be
represented by integral translations on a single set of thermal days.
The chosen representatives lie in the fundamental range for each root.
No constancy at an interior vertex is required. -/
theorem eventually_integral_endpoint_turns (U : Ultrafilter ℕ)
    (same : ∀ᶠ j in U, ∀ arc a,
      (roots arc (vertex v f r j (Link.pathEnd n a))).ζ =
        (marking N (v (Link.pathEnd n a) j)).ζ) :
    ∃ d : Bool → Bool → s.Q → ℤ,
      (∀ arc a i, 0 ≤ d arc a i ∧ d arc a i < N) ∧
      ∀ᶠ j in U, ∀ arc a,
        let z := marking N (v (Link.pathEnd n a) j)
        let w := roots arc (vertex v f r j (Link.pathEnd n a))
        (∀ i, w.r i = z.r i * z.ζ ^ d arc a i) ∧
        between (s := s) z w =
          GeneralLinearGroup.map (Int.castRingHom (ZMod N)) (s.trans (d arc a)) := by
  let z (j : ℕ) (a : Bool) := ScalarSteps.marking N (v (Link.pathEnd n a) j)
  let w (j : ℕ) (arc a : Bool) := roots arc (vertex v f r j (Link.pathEnd n a))
  obtain ⟨e, he⟩ : ∃ e : Bool → Bool → s.Q → ZMod N,
      ∀ᶠ j in U, ∀ arc a, (z j a).offsets (w j arc a) = e arc a :=
    Ultrafilter.eventually_exists_iff.mp
      (.of_forall fun j => ⟨fun arc a => (z j a).offsets (w j arc a), fun _ _ => rfl⟩)
  let d : Bool → Bool → s.Q → ℤ := fun arc a i => (e arc a i).val
  refine ⟨d, ?_, ?_⟩
  · intro arc a i
    exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩
  filter_upwards [same, he] with j hζ hj arc a
  have shift (i) : (w j arc a).r i = (z j a).r i * (z j a).ζ ^ d arc a i := by
    rw [(z j a).root (w j arc a), hj arc a]
    simp only [d, zpow_natCast]
  exact ⟨shift, between_of_integer_offsets _ _ _ (hζ arc a) shift⟩

end Days

attribute [local instance] registerAlphabet

/-- Translating the logarithms by integral offsets changes the measured
flag by the dual finite translation up to arbitrarily small error. Both
markings use the same path endpoints. The translated flags may differ and
all four translations act additively on the measured alphabet. -/
theorem eventually_shifted_flag_room [StateSpace.Facts] {ι : Type} {B : ScaledFamily ι}
    {K S : LogScale B.U} {N R E : ℕ} {η ρ budget : ℝ}
    (F : Measurement B K S N R η) (fit : MatrixModels.Fits B K N R)
    (hρ : 0 < ρ) (size : 10 * E + 10 * s.R ≤ N) (hb : 0 < budget)
    (c : Bool → ι → s.Code) (u : Bool → ι → s.Q → ℂ)
    (d : Bool → Bool → ι → s.Q → ℤ)
    (hx : ∀ t, ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) E
        (s.flag (c t i) (u t i)))
    (hy : ∀ arc t, ∀ᶠ i in B.U, s.GradedGLBounds (2 * ρ * K.height i ^ 9) E
        (s.flag (c t i) (u t i + fun a => (d arc t i a : ℂ)))) :
    let x := fun t => calendarFlag F E (c t) (u t)
    let y := fun arc t => calendarFlag F E (c t) (fun i => u t i + fun a => (d arc t i a : ℂ))
    let e := fun arc t i =>
      GeneralLinearGroup.map (Int.castRingHom (Bits (screen K R i))) (s.trans (d arc t i))
    ∀ᶠ i in B.U, ∀ arc,
      (∀ a u v, ComplexDigits.dual (e arc a i) (u + v) =
        ComplexDigits.dual (e arc a i) u + ComplexDigits.dual (e arc a i) v) ∧
      (dist (y arc false i) (run (ComplexDigits.dual (e arc false i)) (x false i)) +
        dist (run (ComplexDigits.dual (e arc true i)) (x true i)) (y arc true i)) /
          (ScaleCap.width * √(Real.log (K.height i))) < budget := by
  intro x y e
  have grow : Tendsto (fun i => K.height i ^ 2 / K.height i) B.U atTop := by
    refine K.grows.congr' (.of_forall fun i => ?_)
    have pos : 0 < K.height i := zero_lt_two.trans_le (fit.two_le i)
    change K.height i = K.height i ^ 2 / K.height i
    rw [sq, mul_div_cancel_right₀ _ pos.ne']
  refine eventually_all.mpr fun arc => ?_
  refine Filter.Eventually.and (.of_forall fun _ _ => (ComplexDigits.act _).map_add) ?_
  refine eventually_calendar_endpoint_room (s := s) F fit hρ size hb
    (x := fun t i => s.flag (c t i) (u t i))
    (y := fun t i => s.flag (c t i) (u t i + fun a => (d arc t i a : ℂ)))
    hx (hy arc) (fun t i => s.trans (d arc t i)) (H := fun i => K.height i ^ 2) grow ?_
  intro t
  refine .of_forall fun i => ?_
  rw [s.map_trans, s.flag_add_int]
  intro a b
  exact (dist_self _).le.trans (Real.exp_pos _).le

end SectionConjecture.LogBound.PriceChange
