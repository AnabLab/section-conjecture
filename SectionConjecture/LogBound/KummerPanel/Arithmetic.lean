import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
import OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer.Transport
import OAI.NumberTheory.Transcendence.Shared.TatePeriod
import OAI.NumberTheory.Transcendence.Shared.PadicMod

/-!
# The dyadic Kummer local system of a unit

Part K2 of the Kummer panel of `y′` on #2721 (statements in comment 8094427059 there). Let `H`
be a marked base of openai/math (`Hall`), `y` a unit of its ring `H.A`, and `z` a continuous
logarithm of `y` on the marking space `H.Mark`: `exp (z s) = H.eval s y` for every marking `s`.

The dyadic Kummer local system of `y` has rank two. An étale path `r` from the marking `s` to
the marking `t` acts by the matrix `!![χ, 0; -χ κ, 1]` (`dyadicTr`), where
* `χ = (scale 2 r)⁻¹` is the inverse of the `2`-adic cyclotomic character of `r`, and
* `κ = shift 2 y (z s) (z t) r` is openai/math's Kummer cocycle: at every level `n`, the path
  `r` carries the root `exp (z s / 2 ^ n)` of `y` to `exp (z t / 2 ^ n) · ζ ^ κ`, with
  `ζ = exp (2πi / 2 ^ n)`.

This matrix fixes the second basis vector and acts by `χ` on the quotient. It is the inverse
transpose of the homology action `!![χ⁻¹, κ; 0, 1]` (oai-miner's 8094522237, part 4).

Main results:
* `continuous_shift`: the Kummer cocycle is continuous in the path. Modulo `p ^ n` it is
  locally constant, because it is read off from the transport of one `p ^ n`-th root of `y`.
* `shift_dock`: between two markings `s` and `t` of one point, with `z t = z s + 2πi k`, the
  cocycle of the trivial path is `-k` (the sign test of 8094522237, part 4). So the transport
  there is `!![1, 0; k, 1]`, the Betti coordinate change `bettiShift`.
* `exists_arithmeticSystem`: these transports form an `ArithmeticSystem 2 H (Fin 2)` whose
  Betti shifts are `bettiShift`. It is integral (`system_integral`).
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.KummerPanel

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves.Paths
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodLemmas.Kummer
open OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.etaleAnFacts
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory.holds

/-! ## Lower triangular units -/

section Lower

variable {R : Type*} [CommRing R]

/-- The invertible matrix `!![a, 0; c, 1]`, for a unit `a`. -/
def lowerUnit (a : Rˣ) (c : R) : GL (Fin 2) R :=
  ⟨!![(a : R), 0; c, 1], !![((a⁻¹ : Rˣ) : R), 0; -((a⁻¹ : Rˣ) : R) * c, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm c],
    by ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_right_comm _ c]⟩

@[simp] lemma val_lowerUnit (a : Rˣ) (c : R) :
    (lowerUnit a c : Matrix (Fin 2) (Fin 2) R) = !![(a : R), 0; c, 1] := rfl

lemma lowerUnit_mul (a b : Rˣ) (c d : R) :
    lowerUnit a c * lowerUnit b d = lowerUnit (a * b) (c * b + d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma lowerUnit_one : lowerUnit (1 : Rˣ) 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma map_lowerUnit {S : Type*} [CommRing S] (f : R →+* S) (a : Rˣ) (c : R) :
    GeneralLinearGroup.map f (lowerUnit a c) = lowerUnit (Units.map f.toMonoidHom a) (f c) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map_apply]

lemma continuous_lowerUnit [TopologicalSpace R] [IsTopologicalRing R] {X : Type*}
    [TopologicalSpace X] {a : X → Rˣ} {c : X → R} (ha : Continuous a) (hc : Continuous c) :
    Continuous fun x => lowerUnit (a x) (c x) := by
  refine Units.continuous_iff.mpr ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · fin_cases i <;> fin_cases j
    exacts [Units.continuous_val.comp ha, continuous_const, hc, continuous_const]
  · fin_cases i <;> fin_cases j
    exacts [Units.continuous_coe_inv.comp ha, continuous_const,
      ((Units.continuous_coe_inv.comp ha).neg).mul hc, continuous_const]

end Lower

/-! ## Continuity of the Kummer cocycle -/

section Continuity

variable {p : ℕ} [Fact p.Prime]

/-- The powers `ζ ^ k`, `k < p ^ n`, of the primitive root `ζ = exp (2πi / p ^ n)` are
distinct. -/
lemma injective_pow_val (n : ℕ) :
    Function.Injective fun k : ZMod (p ^ n) => fraction p n tau ^ k.val := by
  have hp := (Fact.out : p.Prime).pos
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne'⟩
  have prim := Complex.isPrimitiveRoot_exp (p ^ n) (pow_ne_zero _ hp.ne')
  rw [Nat.cast_pow] at prim
  intro k l h
  exact ZMod.val_injective _ (prim.pow_inj (ZMod.val_lt k) (ZMod.val_lt l) h)

variable {A : Type} [CommRing A] [Algebra ℚ A] [IsDomain A] {x z : (Sp A).pt ℂ} {y : Aˣ}
  {a b : ℂ}

/-- Modulo `p ^ n`, the Kummer cocycle is locally constant in the path: it is read off from
where the path carries the root `exp (a / p ^ n)` of `y`. -/
theorem isLocallyConstant_toZModPow_shift (ha : Log x y a) (hb : Log z y b) (n : ℕ) :
    IsLocallyConstant fun w : ComplexEtalePath x z =>
      PadicInt.toZModPow n (shift p y a b w) := by
  let r : (cover p y n).Roots (Arch.toGeomPt x) :=
    ⟨fraction p n a, (fraction_raise p n a).trans ha⟩
  have key (w : ComplexEtalePath x z) :
      twist p n (shift p y a b w) = ((cover p y n).tr w r).val / fraction p n b := by
    rw [← (traces_shift p ha hb w n).eq_tr (t := r) rfl,
      mul_div_cancel_left₀ _ (fraction_ne p n b)]
  have hc : IsLocallyConstant fun w : ComplexEtalePath x z => twist p n (shift p y a b w) := by
    rw [funext key]
    exact (cover p y n).locallyConstant_tr.comp fun e => (e r).val / fraction p n b
  exact IsLocallyConstant.desc _ (fun k : ZMod (p ^ n) => fraction p n tau ^ k.val) hc
    (injective_pow_val n)

/-- **The Kummer cocycle is continuous in the path.** -/
theorem continuous_shift (ha : Log x y a) (hb : Log z y b) :
    Continuous fun w : ComplexEtalePath x z => shift p y a b w := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine continuous_iff_continuousAt.mpr fun w => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ hp)
  filter_upwards [((isLocallyConstant_toZModPow_shift ha hb n).isOpen_fiber _).mem_nhds
    (rfl : PadicInt.toZModPow n (shift p y a b w) = _)] with w' hw'
  rw [dist_eq_norm]
  exact ((PadicInt.toZModPow_eq_iff_norm n _ _).mp hw').trans_lt hn

/-- The level-`n` twist of an integer `k` is `exp (2πi k / p ^ n)`. -/
lemma twist_intCast (n : ℕ) (k : ℤ) : twist p n (k : ℤ_[p]) = fraction p n (k * tau) := by
  induction k using Int.induction_on with
  | zero => simp [twist_zero, fraction]
  | succ i ih =>
    push_cast at ih ⊢
    rw [twist_add, ih, twist_one, add_mul, one_mul, fraction_add]
  | pred i ih =>
    push_cast at ih ⊢
    have h1 := twist_add p n (-(i : ℤ_[p]) - 1) 1
    rw [sub_add_cancel, twist_one, ih] at h1
    have h2 := fraction_add p n ((-(i : ℂ) - 1) * tau) tau
    rw [show (-(i : ℂ) - 1) * tau + tau = -(i : ℂ) * tau by ring] at h2
    exact mul_right_cancel₀ (fraction_ne p n tau) (h1.symm.trans h2)

end Continuity

/-! ## The dyadic system of a unit with a logarithm -/

variable {H : Hall}

/-- A logarithm of `y` at the marking `s` is a logarithm of `y` at the point `H.seat (H.loc s)`
of `Spec H.A`, in the sense of `PeriodLemmas.Kummer.Log`. -/
lemma log_seat {y : H.Aˣ} {s : H.Mark} {a : ℂ} (h : Complex.exp a = H.eval s y) :
    Log (H.seat (H.loc s)) y a := by
  change Complex.exp a = (Sp.pt (H.loc s).toRingHom).toRingHom y
  rw [Sp.toRingHom_pt]
  exact h

/-- The cyclotomic character of the trivial path between two names of one point is `1`. -/
lemma scale_dock {x x' : H.Pt} (e : x = x') : scale 2 (H.dock e) = 1 :=
  (pullback_embeddingPath 2 (Sp.map (algebraMap ℚ H.A))
    (H.carrier (.id ℂ) fun a => by rw [e]; rfl) (RingEquiv.refl ℂ) rfl).trans
    (map_one (cyclotomicCharacter ℂ 2))

variable {y : H.Aˣ} {z : C(H.Mark, ℂ)} (hz : ∀ s, Complex.exp (z s) = H.eval s y)
include hz

/-- Over one point, two values of the logarithm differ by an integer multiple of `2πi`. -/
theorem exists_int_eq (s t : H.Mark) (e : H.loc s = H.loc t) :
    ∃ k : ℤ, z t = z s + k * tatePeriod := by
  have h : Complex.exp (z t) = Complex.exp (z s) := by simp only [hz, Hall.eval, e]
  exact Complex.exp_eq_exp_iff_exists_int.mp h

/-- The integer `k` with `z t = z s + 2πi k`. -/
def deck (s t : H.Mark) (e : H.loc s = H.loc t) : ℤ := (exists_int_eq hz s t e).choose

lemma deck_spec (s t : H.Mark) (e : H.loc s = H.loc t) :
    z t = z s + deck hz s t e * tatePeriod :=
  (exists_int_eq hz s t e).choose_spec

/-- The Betti coordinate change `!![1, 0; k, 1]` between two markings of one point, with
`k = deck hz s t e`. -/
def bettiShift (s t : H.Mark) (e : H.loc s = H.loc t) : GL (Fin 2) ℚ :=
  lowerUnit 1 (deck hz s t e : ℚ)

lemma val_bettiShift (s t : H.Mark) (e : H.loc s = H.loc t) :
    (bettiShift hz s t e : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 0; (deck hz s t e : ℚ), 1] := by
  simp [bettiShift]

/-- **The sign of the Kummer cocycle on a deck change.** On the trivial path between two
markings `s`, `t` of one point, with `z t = z s + 2πi k`, the Kummer cocycle is `-k`: the root
`exp (z s / 2 ^ n)` stays where it is, and equals `exp (z t / 2 ^ n) · ζ ^ (-k)`. -/
theorem shift_dock (s t : H.Mark) (e : H.loc s = H.loc t) :
    shift 2 y (z s) (z t) (H.dock e) = -(deck hz s t e : ℤ_[2]) := by
  set k := deck hz s t e
  have hk : z t = z s + k * tau := deck_spec hz s t e
  refine twist_ext 2 fun n => ?_
  have h := shift_field 2 (log_seat (hz s)) (log_seat (hz t))
    (H.carrier (.id ℂ) fun a => by rw [e]; rfl) n
  change fraction 2 n (z s) =
    fraction 2 n (z t) * twist 2 n (shift 2 y (z s) (z t) (H.dock e)) at h
  have hzt : fraction 2 n (z t) = fraction 2 n (z s) * fraction 2 n (k * tau) := by
    rw [hk, fraction_add]
  rw [hzt] at h
  have hT : fraction 2 n (k * tau) * twist 2 n (shift 2 y (z s) (z t) (H.dock e)) = 1 :=
    mul_left_cancel₀ (fraction_ne 2 n (z s)) (by rw [mul_one, ← mul_assoc]; exact h.symm)
  have hk' : twist 2 n (-(k : ℤ_[2])) * fraction 2 n (k * tau) = 1 := by
    rw [← twist_intCast, ← twist_add, neg_add_cancel, twist_zero]
  calc twist 2 n (shift 2 y (z s) (z t) (H.dock e))
      = twist 2 n (-(k : ℤ_[2])) * fraction 2 n (k * tau) *
          twist 2 n (shift 2 y (z s) (z t) (H.dock e)) := by rw [hk', one_mul]
    _ = twist 2 n (-(k : ℤ_[2])) := by rw [mul_assoc, hT, mul_one]

omit hz in
/-- The dyadic transport along an étale path `r`, in the Betti basis: `!![χ, 0; -χ κ, 1]`, with
`χ = (scale 2 r)⁻¹` the inverse cyclotomic character and `κ = shift 2 y (z s) (z t) r` the
Kummer cocycle between the logarithms. -/
def dyadicTr (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    Matrix (Fin 2) (Fin 2) ℚ_[2] :=
  let χ : ℚ_[2] := (((scale 2 r)⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
  !![χ, 0; -χ * (shift 2 y (z s) (z t) r : ℚ_[2]), 1]

omit hz in
/-- The integral form of `dyadicTr`. -/
def intTr (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) : GL (Fin 2) ℤ_[2] :=
  lowerUnit (scale 2 r)⁻¹ (-(((scale 2 r)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * shift 2 y (z s) (z t) r)

theorem continuous_intTr (s t : H.Mark) : Continuous (intTr (y := y) (z := z) s t) := by
  have hχ : Continuous fun r : H.Route (H.loc s) (H.loc t) => (scale 2 r)⁻¹ :=
    (continuous_pullback 2 _).inv
  exact continuous_lowerUnit hχ (((Units.continuous_val.comp hχ).neg).mul
    (continuous_shift (log_seat (hz s)) (log_seat (hz t))))

theorem intTr_trans (s t u : H.Mark) (r : H.Route (H.loc s) (H.loc t))
    (r' : H.Route (H.loc t) (H.loc u)) :
    intTr (y := y) (z := z) s u (r.trans r') =
      intTr (y := y) (z := z) t u r' * intTr (y := y) (z := z) s t r := by
  have hκ := shift_trans 2 (log_seat (hz s)) (log_seat (hz t)) (log_seat (hz u)) r r'
  have hχ : scale 2 (r.trans r') = scale 2 r' * scale 2 r := pullback_trans 2 _ r r'
  have h1 : (((scale 2 r')⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * (scale 2 r' : ℤ_[2]) = 1 := Units.inv_mul _
  simp only [intTr]
  rw [lowerUnit_mul, hκ, hχ]
  congr 1
  · exact mul_inv _ _
  · rw [mul_inv, Units.val_mul]
    linear_combination (-((((scale 2 r)⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) * shift 2 y (z s) (z t) r)) * h1

theorem intTr_sail (s t : H.Mark) (q : Path.Homotopic.Quotient s t) :
    intTr (y := y) (z := z) s t (H.sail (q.map H.loc)) = 1 := by
  have e : H.sail (q.map H.loc) = Arch.path (H.seat.comp H.loc) q := Arch.path_map _ _ _
  have hχ : scale 2 (H.sail (q.map H.loc)) = 1 :=
    pullback_analyticPath 2 _ H.seat (q.map H.loc)
  have hκ : shift 2 y (z s) (z t) (H.sail (q.map H.loc)) = 0 := by
    rw [e]
    exact shift_walk 2 (H.seat.comp H.loc) z (fun u => log_seat (hz u)) q
  rw [intTr, hχ, hκ, mul_zero, inv_one, lowerUnit_one]

theorem intTr_dock (s t : H.Mark) (e : H.loc s = H.loc t) :
    intTr (y := y) (z := z) s t (H.dock e) = lowerUnit 1 (deck hz s t e : ℤ_[2]) := by
  rw [intTr, scale_dock, shift_dock hz, inv_one]
  simp only [Units.val_one, neg_mul, one_mul, neg_neg]

/-- **The dyadic Kummer local system of `y`**, with transports `dyadicTr` and Betti shifts
`bettiShift`. -/
def system : ArithmeticSystem 2 H (Fin 2) where
  tr s t r := GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) (intTr (y := y) (z := z) s t r)
  shift s t e := bettiShift hz s t e
  continuous_tr s t :=
    (Units.continuous_map (continuous_id.matrix_map PadicInt.isOpenEmbedding_coe.continuous)).comp
      (continuous_intTr hz s t)
  tr_trans s t u r r' := by rw [intTr_trans hz, map_mul]
  tr_sail s t q := by rw [intTr_sail hz, map_one]
  tr_dock s t e := by
    rw [intTr_dock hz, bettiShift, map_lowerUnit, map_lowerUnit]
    simp

/-- The dyadic Kummer system is integral: its transports are the images of `intTr`. -/
theorem system_integral : (system hz).Integral := fun s t r => ⟨intTr s t r, rfl⟩

/-- (K2) **The dyadic Kummer local system.** There is an arithmetic system whose transport along
an étale path is `dyadicTr` and whose Betti shifts are those of the logarithm `z`. -/
theorem exists_arithmeticSystem :
    ∃ A : ArithmeticSystem 2 H (Fin 2),
      (∀ s t r, (A.tr s t r).val = dyadicTr (y := y) (z := z) s t r) ∧
      ∀ s t e, A.shift s t e = bettiShift hz s t e := by
  refine ⟨system hz, fun s t r => ?_, fun _ _ _ => rfl⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [system, intTr, dyadicTr, Matrix.GeneralLinearGroup.map_apply, PadicInt.algebraMap_apply]
  exact (eq_inv_of_mul_eq_one_left
    (by rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one])).symm

end SectionConjecture.LogBound.KummerPanel
