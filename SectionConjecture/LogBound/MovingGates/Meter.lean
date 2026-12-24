import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Meter
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Env
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Press
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Step
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Frame
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.ScalarChange
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.BlockCost
import OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.ScalarRestriction
import Mathlib.Algebra.Order.Monoid.Prod

/-!
# The price of an elementary step, in several Puiseux variables

This is the multi-variable version of openai/math's `CompositeHeights.Meter`: the price of the
elementary step `Jet.step` from the prices of its endpoints (*Arithmetic estimates* K.3.1,
[M] (K3step)). openai/math works with two variables (`Bool`); here the Puiseux variables form an
arbitrary finite type `J`, with root orders `e : J → ℕ+` and one pole variable `j₀`.

* `pin e j₀ k`: the pole allowance of `k` units of `w = (variable j₀)^(e j₀)`.
* `Ink J`: a main slope `s` (also the offset per order) and slopes `h v j ≤ s v` per variable.
* `Tag w e j₀ f A`: the matrix `A` has the price `f : Fare` (pole allowance and offset) at every
  embedding, as a `Quote` with the slopes of `w`. Prices of sums, products, negatives, `1` and
  permutation matrices (`Tag.add`, `Tag.mul`, `Tag.neg`, `Tag.sub`, `tag_one`, `tag_pmat`).
* `Spot`, `Runs`: the prices of an endpoint `χ : F →+* Puiseux J qbar`, of its line coordinate
  and of its Taylor coefficients.
* `tag_step`: from the prices of both endpoints, the step `Jet.step` has eventually the price
  `f + w.tick (10 * D)` for every width `d + l ≤ D`, every permutation representation and both
  normalizations.
* `level`, `minted`: flatten all slopes to `s` and descend to a number field, giving a full
  `GrowthBudget` (`paid`) as in openai/math's `Counter`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MovingGates

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux Arith Filter
open CompositeHeights (Airy Fare totalCharge_nonneg fee_nonneg fee_ok budget_fee Wage
  press_quote)
open scoped Kronecker PowerSeries

variable {J : Type}

/-! ## Pole allowance -/

section Pin

variable [DecidableEq J] (e : J → ℕ+) (j₀ : J)

/-- `k` units of `w = (variable j₀)^(e j₀)`: pole allowance `e j₀ * k` in the variable `j₀`. -/
def pin (k : ℕ) : J → ℤ := Pi.single j₀ ((e j₀ : ℤ) * k)

/-- No units of `w`. -/
@[simp] theorem pin_zero : pin e j₀ 0 = 0 := by simp [pin]

/-- Units of `w` add up. -/
theorem pin_add (k l : ℕ) : pin e j₀ (k + l) = pin e j₀ k + pin e j₀ l := by
  simp [pin, mul_add, Pi.single_add]

/-- More units of `w`, larger allowance. -/
theorem pin_mono : Monotone (pin e j₀) := fun _ _ h =>
  Pi.single_le_single.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (by positivity))

/-- The allowance is nonnegative. -/
theorem pin_nonneg (k : ℕ) : 0 ≤ pin e j₀ k := by simpa using pin_mono e j₀ (Nat.zero_le k)

/-- `k` units of `w` are `k` times one unit. -/
theorem pin_eq_smul (k : ℕ) : pin e j₀ k = k • pin e j₀ 1 := by
  ext j
  by_cases hj : j = j₀
  · subst hj
    simp [pin, mul_comm]
  · simp [pin, hj]

/-- The depth of `k` units of `w` is `k` times the slope in the variable `j₀`. -/
@[simp] theorem depth_pin [Fintype J] (h : J → ℝ) (k : ℕ) : depth e h (pin e j₀ k) = h j₀ * k := by
  rw [depth, Finset.sum_eq_single j₀ (fun j _ hj => by simp [pin, hj]) (by simp)]
  have : ((e j₀ : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [pin, Pi.single_eq_same, Int.cast_mul, Int.cast_natCast]
  field_simp

end Pin

/-! ## Slopes and fares -/

/-- Slopes in use: a main slope `s`, which is also the offset per order, and a slope per
variable, bounded by `s`. -/
structure Ink (J : Type) where
  /-- The main slope, and the offset per order of a Taylor coefficient. -/
  s : Airy qbar
  /-- The slopes per variable. -/
  h : Emb qbar → J → ℝ
  /-- The slopes per variable are nonnegative. -/
  h_nonneg : ∀ (v : Emb qbar) (j : J), 0 ≤ h v j
  /-- The slopes per variable are at most the main slope. -/
  hs : ∀ (v : Emb qbar) (j : J), h v j ≤ s v
  /-- The main slope pays for the archimedean losses. -/
  lamp : ∀ v : Emb qbar, infinity v.base ≤ s v

/-- The slopes are nonnegative. -/
theorem Ink.nn (w : Ink J) (v : Emb qbar) : 0 ≤ w.h v := fun j => w.h_nonneg v j

/-- `n` units of pole allowance, with offset `n • s`. -/
def Ink.tick (w : Ink J) (n : ℕ) : Fare := (n, n • w.s)

/-- Ticks add up. -/
theorem tick_add (w : Ink J) (a b : ℕ) : w.tick (a + b) = w.tick a + w.tick b :=
  Prod.ext rfl (add_nsmul ..)

/-- More ticks cost more. -/
theorem tick_mono (w : Ink J) : Monotone w.tick :=
  fun _ _ h => ⟨h, fun _ => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (w.s.nonneg _)⟩

local instance : IsDirectedOrder Fare :=
  ⟨fun a b => ⟨a + b, le_add_of_nonneg_right (totalCharge_nonneg _),
    le_add_of_nonneg_left (totalCharge_nonneg _)⟩⟩

local instance : Nonempty Fare := ⟨0⟩

variable [Fintype J] [DecidableEq J]

/-! ## Price tags -/

/-- A matrix with a price tag: at every embedding, a `Quote` with the slopes of `w`, the pole
allowance `pin e j₀ f.1` and the offset `f.2`. -/
def Tag (w : Ink J) (e : J → ℕ+) (j₀ : J) (f : Fare)
    {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X Y (Puiseux J qbar)) : Prop :=
  ∀ v : Emb qbar, Quote e v.base v.cHom (w.h v) (pin e j₀ f.1) (f.2 v) A

variable {w : Ink J} {e : J → ℕ+} {j₀ : J} {f g : Fare}
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- A price tag stays valid at a higher price. -/
theorem Tag.mono {A : Matrix X Y (Puiseux J qbar)}
    (ha : Tag w e j₀ f A) (h : f ≤ g) :
    Tag w e j₀ g A :=
  fun v => (ha v).mono le_rfl (w.nn _) (pin_mono e j₀ h.1) (h.2 v)

/-- Archimedean losses `n` are paid by `n` ticks. -/
theorem upcharge (n : ℕ) {A : Matrix X Y (Puiseux J qbar)}
    (h : ∀ v : Emb qbar,
      Quote e v.base v.cHom (w.h v) (pin e j₀ f.1)
        (f.2 v + infinity v.base * n) A) :
    Tag w e j₀ (f + w.tick n) A := by
  intro v
  refine (h v).mono le_rfl (w.nn _) (pin_mono e j₀ (Nat.le_add_right ..)) ?_
  change _ ≤ _ + n * w.s v
  rw [mul_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (w.lamp _) (Nat.cast_nonneg _))

/-- The price of a sum: one tick more. -/
theorem Tag.add {A B : Matrix X Y (Puiseux J qbar)}
    (ha : Tag w e j₀ f A) (hb : Tag w e j₀ f B) :
    Tag w e j₀ (f + w.tick 1) (A + B) := by
  refine upcharge 1 (fun v => ?_)
  rw [Nat.cast_one, mul_one]
  exact (ha v).add_same (hb v)

/-- The price of a product: the sum of the prices. -/
theorem Tag.mul {A : Matrix X Y (Puiseux J qbar)} {B : Matrix Y Z (Puiseux J qbar)}
    (ha : Tag w e j₀ f A) (hb : Tag w e j₀ g B) :
    Tag w e j₀ (f + g) (A * B) := by
  intro v
  rw [Prod.fst_add, pin_add]
  exact (ha v).mul (hb v)

/-- The price of a negative: the same. -/
theorem Tag.neg {A : Matrix X Y (Puiseux J qbar)} (ha : Tag w e j₀ f A) :
    Tag w e j₀ f (-A) :=
  fun v => (ha v).neg

/-- The price of a difference: one tick more. -/
theorem Tag.sub {A B : Matrix X Y (Puiseux J qbar)}
    (ha : Tag w e j₀ f A) (hb : Tag w e j₀ f B) :
    Tag w e j₀ (f + w.tick 1) (A - B) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

/-- The identity matrix has every price. -/
theorem tag_one [DecidableEq X] : Tag w e j₀ f (1 : Matrix X X (Puiseux J qbar)) := by
  refine Tag.mono (f := 0) (fun v => ?_) (totalCharge_nonneg _)
  rw [Prod.fst_zero, pin_zero]
  exact quote_one

/-- A permutation matrix has every price. -/
theorem tag_pmat [DecidableEq Y] (π : Y ≃ X) :
    Tag w e j₀ f (π.pmat (Puiseux J qbar)) := by
  refine Tag.mono (f := 0) (fun v => ?_) (totalCharge_nonneg _)
  rw [Prod.fst_zero, pin_zero]
  exact quote_pmat π

/-- The matrix of a bijection has every price. -/
theorem tag_toMatrix [DecidableEq Y] (π : X ≃ Y) :
    Tag w e j₀ f (π.toPEquiv.toMatrix : Matrix X Y (Puiseux J qbar)) :=
  tag_pmat π.symm

/-- A scalar with a price tag. -/
abbrev Stamp (w : Ink J) (e : J → ℕ+) (j₀ : J) (f : Fare) (x : Puiseux J qbar) :=
  Tag w e j₀ f (box x)

/-- The price of a product of scalars: the sum of the prices. -/
theorem stamp_mul {a b : Puiseux J qbar} (ha : Stamp w e j₀ f a) (hb : Stamp w e j₀ g b) :
    Stamp w e j₀ (f + g) (a * b) := by
  intro v
  rw [Prod.fst_add, pin_add]
  exact Bill.mul (ha v) (hb v)

/-- The scalar `1` has every price. -/
theorem stamp_one : Stamp w e j₀ f 1 := by
  refine Tag.mono ?_ (totalCharge_nonneg _)
  intro v
  rw [Prod.fst_zero, pin_zero]
  exact bill_one

/-- The price of a power of a scalar priced in ticks. -/
theorem stamp_pow {a : Puiseux J qbar} {n : ℕ} (ha : Stamp w e j₀ (w.tick n) a) (k : ℕ) :
    Stamp w e j₀ (w.tick (n * k)) (a ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact stamp_one
  | succ k ih => rw [pow_succ, Nat.mul_succ, tick_add]; exact stamp_mul ih ha

/-! ## Endpoint prices -/

section Frame

variable {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A} {F : Torsor C.B G}

omit [DecidableEq J] in
/-- The price of the line coordinate at an endpoint: offset `s`, no pole. -/
def Spot (w : Ink J) (e : J → ℕ+) (χ : F →+* Puiseux J qbar) : Prop :=
  ∀ v : Emb qbar, Bill e v.base v.cHom (w.h v) 0 (w.s v) (χ (Jet.coord C F))

/-- The prices of the Taylor coefficients at an endpoint: at order `k`, `k + p` units of pole
and offset `o + k * s`, for constants `p`, `o` depending on the function. -/
def Runs (w : Ink J) (e : J → ℕ+) (j₀ : J) (χ : F →+* Puiseux J qbar) : Prop :=
  ∃ t, Jet.IsSlide C F χ 1 t ∧
    ∀ y, ∃ (p : ℕ) (o : Airy qbar), ∀ (v : Emb qbar) k,
      Bill e v.base v.cHom (w.h v) (pin e j₀ (k + p)) (o v + w.s v * k)
        (PowerSeries.coeff k (t y))

/-! ## Frame series -/

private lemma ticket_cut {χ : F →+* Puiseux J qbar} (hr : Runs w e j₀ χ)
    (l : List (qbar × F)) :
    ∀ᶠ f : Fare in atTop, ∀ a, Stamp w e j₀ (w.tick 2) a → ∀ k,
      Stamp w e j₀ (f + w.tick (3 * k))
        (PowerSeries.coeff k (Jet.cut C F HahnSeries.C χ a l)) := by
  induction l with
  | nil =>
    exact .of_forall fun _ _ _ k _ => by
      simp only [Jet.cut, Jet.price, List.map_nil, List.sum_nil, map_zero]
      exact bill_zero
  | cons p l ih =>
    obtain ⟨f, hf⟩ := ih.exists
    obtain ⟨t, ht, hr⟩ := hr
    rw [ht.eq_slide] at hr
    obtain ⟨n, o, h⟩ := hr p.2
    let g : Fare := (0, ⟨fun v => fee v p.1, fun v => fee_nonneg .., (budget_fee _).light⟩)
    obtain ⟨u', hfu, hgu⟩ := directed_of (· ≤ ·) f (g + (n, o))
    filter_upwards [eventually_ge_atTop (u' + w.tick 1)] with f' hf' a ha k
    rw [Jet.cut, Jet.price, List.map_cons, List.sum_cons, map_add, RingHom.comp_apply,
      PowerSeries.coeff_C_mul]
    refine (Tag.add ?_ ((hf a ha k).mono (add_le_add hfu le_rfl))).mono ?_
    · rw [Jet.slide_rescale, RingHom.comp_apply, PowerSeries.coeff_rescale]
      have hg : Stamp w e j₀ g (HahnSeries.C p.1) := by
        intro v
        rw [show g.1 = 0 from rfl, pin_zero]
        apply bill_C
        rw [Emb.norm_cHom]
        exact fee_ok ..
      have hx : Stamp w e j₀ ((n, o) + w.tick k)
          (PowerSeries.coeff k (Jet.slide C F χ 1 p.2)) := by
        intro v
        specialize h v k
        rw [add_comm k, mul_comm] at h
        exact h
      refine (stamp_mul hg (stamp_mul (stamp_pow ha k) hx)).mono ?_
      rw [add_left_comm (w.tick _), ← add_assoc, ← tick_add,
        show 2 * k + k = 3 * k by omega]
      exact add_le_add hgu le_rfl
    · rw [add_right_comm]
      exact add_le_add hf' le_rfl

variable [Fintype G]

/-- Both shapes of frame. A constant offset absorbs all kit and group
costs; doesn't depend on number of columns used to evaluate ρ. -/
private lemma panel {χ : F →+* Puiseux J qbar} (hr : Runs w e j₀ χ)
    {I I' : Type} [Fintype I] [Fintype I'] (p : I → I' → G → List (qbar × F)) :
    ∀ᶠ f : Fare in atTop,
      ∀ {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U] [DecidableEq U]
        (a), Stamp w e j₀ (w.tick 2) a →
        ∀ (ρ : G → Equiv.Perm U) (x : I × U ≃ X) (y : I' × U ≃ Y)
          (M : Matrix X Y (PowerSeries (Puiseux J qbar))),
          (∀ i j k l, M (x (i, k)) (y (j, l)) =
            ∑ g, if ρ g l = k then Jet.cut C F HahnSeries.C χ a (p i j g) else 0) →
          ∀ d, Tag w e j₀ (f + w.tick (5 * d)) (jetMat d M) := by
  obtain ⟨f, h⟩ := (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_all.mpr fun g => ticket_cut hr (p i j g)).exists
  let l := Fintype.card G
  let n := Fintype.card I + Fintype.card I'
  filter_upwards [eventually_ge_atTop (f + w.tick (l + n))]
    with f' hf X Y U _ _ _ _ a ha ρ x y M hM d
  have hcost : (f + w.tick (3 * d)) + w.tick (l + n + 2 * d) ≤ f' + w.tick (5 * d) := by
    rw [add_assoc, ← tick_add, show 3 * d + (l + n + 2 * d) = (l + n) + 5 * d by omega,
      tick_add, ← add_assoc]
    exact add_le_add hf le_rfl
  refine Tag.mono (upcharge _ (fun v => ?_)) hcost
  rw [Nat.cast_add, mul_add, Nat.cast_mul, Nat.cast_ofNat, ← add_assoc]
  apply quote_jetMat
  intro t ht
  let K := M.map (PowerSeries.coeff t)
  change Quote _ _ _ _ _ _ K
  rw [Nat.cast_add, mul_add, ← add_assoc,
    show (n : ℝ) = (Fintype.card I : ℝ) + Fintype.card I' from Nat.cast_add ..]
  suffices qq : Quote e v.base v.cHom (w.h v) (pin e j₀ (f + w.tick (3 * d)).1)
      ((f + w.tick (3 * d)).2 v + infinity v.base * l +
        infinity v.base * ((Fintype.card I : ℝ) + Fintype.card I'))
        (K.reindex x.symm y.symm) by
    simpa using qq.reindex x y
  refine quote_block (fun i j => ?_)
  have hq (g : G) := (h i j g a ha t).mono (add_le_add le_rfl
    (tick_mono _ (Nat.mul_le_mul_left _ ht.le))) v
  let c g := PowerSeries.coeff t (Jet.cut C F HahnSeries.C χ a (p i j g))
  have he : (K.reindex x.symm y.symm).submatrix (Prod.mk i) (Prod.mk j) =
      Jet.beat ρ c := by
    ext k l : 1
    simp [Jet.beat_apply, K, hM, apply_ite (PowerSeries.coeff t), c]
  rw [he, Jet.beat]
  refine quote_total fun g => ?_
  simpa only [add_zero] using Bill.smul (hq g) (quote_pmat (ρ g))

/-! ## The elementary step -/

omit [Fintype G] in
private lemma stamp_spot {p q : F →+* Puiseux J qbar} (hp : Spot w e p) (hq : Spot w e q) :
    Stamp w e j₀ (w.tick 2) (q (Jet.coord C F) - p (Jet.coord C F)) := by
  intro v
  rw [sub_eq_add_neg]
  refine ((hq v).add_same (hp v).neg).mono le_rfl (w.nn _) (pin_nonneg _ _ _) ?_
  change _ ≤ ((2 : ℕ) : ℝ) * w.s v
  push_cast
  linarith only [w.lamp v]

omit [Fintype G] in
private lemma tag_translate (U : Type) [Fintype U] [DecidableEq U] (d l : ℕ)
    {δ : Puiseux J qbar} (h : Stamp w e j₀ (w.tick 2) δ) :
    Tag w e j₀ (w.tick (d + 4 * l))
      ((1 : Matrix U U (Puiseux J qbar)) ⊗ₖ translateMat d l δ) := by
  rw [show d + 4 * l = 2 * l + (d + l * 2) by omega, tick_add]
  refine upcharge _ (fun v => ?_)
  have k := quote_translateMat d fun k (hk : k < l) =>
    ((stamp_pow h k).mono (tick_mono _ (Nat.mul_le_mul_left _ hk.le))) v
  simpa only [zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    using (quote_one (X := U)).kron k

/-- The price of the elementary step `Jet.step` (*Arithmetic estimates* K.3.1, [M] (K3step)),
from the prices of its endpoints: eventually `f + w.tick (10 * D)` for all widths
`d + l ≤ D`, permutation representations and normalizations. -/
theorem tag_step {p q : F →+* Puiseux J qbar}
    (hp : Spot w e p ∧ Runs w e j₀ p) (hq : Spot w e q ∧ Runs w e j₀ q) (k : Jet.Kit C F) :
    ∀ᶠ f : Fare in atTop, ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : G → Equiv.Perm X)
        (norm : Bool) (D d l : ℕ), d + l ≤ D →
      Tag w e j₀ (f + w.tick (10 * D)) (Jet.step C F k HahnSeries.C ρ p q norm d l) := by
  obtain ⟨f, A⟩ := (panel hp.2 fun i (_ : Unit) => k.F' i).exists
  obtain ⟨g, B⟩ := (panel hq.2 fun (_ : Unit) j => k.F j).exists
  filter_upwards [eventually_ge_atTop (f + g)] with h hh X _ _ ρ norm D d l hD
  let z := q (Jet.coord C F) - p (Jet.coord C F)
  have hz : Stamp w e j₀ (w.tick 2) z := stamp_spot hp.1 hq.1
  have ha : Stamp w e j₀ (w.tick 2) (if norm then z else 1) := by
    split; exact hz; exact stamp_one
  have hb : Stamp w e j₀ (w.tick 2) (if norm then 1 else z) := by
    split; exact stamp_one; exact hz
  have hb' : Stamp w e j₀ (w.tick 2) (-(if norm then 1 else z)) := fun v => (hb v).neg
  unfold Jet.step Lift.gate
  refine Tag.mono (Tag.mul (tag_translate _ _ _ hb') (Tag.mul
    (B _ ha ρ (Equiv.punitProd _) (.refl _) _ (by intros; rfl) l)
    ((tag_translate _ _ _ hb).mul
      (A _ ha ρ (.refl _) (Equiv.punitProd _) _ (by intros; rfl) d)))) ?_
  calc
    _ = f + g + w.tick ((d + 4 * l) + (5 * l) + (l + 4 * d) + 5 * d) := by
      simp only [tick_add]; ac_rfl
    _ ≤ _ := add_le_add hh (tick_mono _ (by omega))

end Frame

/-! ## Descent to a number field -/

section Field

variable {K : Type} [Field K] [NumberField K]

/-- Flatten all slopes to the main slope `s`, paying the ticks with poles in `w`. -/
theorem level {n : ℕ} {M : Matrix X Y (Puiseux J qbar)}
    (h : Tag w e j₀ (f + w.tick n) M) (v : Emb qbar) :
    Quote e v.base v.cHom (fun _ => w.s v) (pin e j₀ (2 * n + f.1)) (f.2 v) M := by
  have flat : w.h v ≤ fun _ => w.s v := fun j => w.hs v j
  refine ((h v).mono flat (fun _ => w.s.nonneg v) le_rfl le_rfl).discount ?_
  intro i hi
  change 0 ≤ _ ∧ f.2 v + n * w.s v + depth _ _ (i + pin e j₀ (f.1 + n)) ≤ _
  rw [show 2 * n + f.1 = f.1 + n + n by omega, pin_add e j₀ _ n, ← add_assoc,
    depth_add_right (k := pin e j₀ n), depth_pin]
  exact ⟨add_nonneg ((h v).pole i hi) (pin_nonneg _ _ _), le_of_eq (by ring)⟩

omit [Fintype J] [DecidableEq J] in
/-- Slopes and offsets over the number field `K`: the main slope `s` pressed down to `K`, and
a summable offset `b` on places. -/
def mint (w : Ink J) (φ : K →+* qbar)
    (b : Option Nat.Primes → ℝ) (nn : ∀ p, 0 ≤ b p) (sm : Summable b) : Wage K where
  a p σ := w.s.press φ (Emb.ofCompleted p σ)
  b p _ := b p
  a_nonneg _ _ := (w.s.press φ).nonneg _
  b_nonneg _ _ := nn _
  a_sum := (w.s.press φ).total.summable
  b_sum := by simpa
  local_eq _ _ _ he := ⟨w.s.press_eq_norm _ he, rfl⟩

omit [Fintype J] in
/-- The budget of a `Wage` with `m` units of pole allowance in `w`, the same slope in all
variables. -/
def paid (f : Wage K) (e : J → ℕ+) (j₀ : J) (m : ℕ) : GrowthBudget K e where
  m := pin e j₀ m
  m_nonneg := pin_nonneg e j₀ m
  b := f.b
  h v σ _ := f.a v σ
  b_nonneg := f.b_nonneg
  h_nonneg v σ _ := f.a_nonneg v σ
  b_summable := f.b_sum
  h_summable _ := f.a_sum

variable {φ : K →+* qbar} {b : Option Nat.Primes → ℝ}
  {nn : ∀ p, 0 ≤ b p} {sm : Summable b}

/-- A priced matrix over `K` satisfies the full budget `paid (mint w φ b nn sm)` with
`gap + f.1` units of pole allowance, for `2 * n ≤ gap` and offsets `f.2 v ≤ b v.base`. -/
theorem minted {n gap : ℕ} {M : Matrix X Y (Puiseux J qbar)}
    (h : Tag w e j₀ (f + w.tick n) M) (hM : OnM φ M)
    (top : ∀ v : Emb qbar, f.2 v ≤ b v.base) (cap : 2 * n ≤ gap) :
    (paid (mint w φ b nn sm) e j₀ (gap + f.1)).Full (downM φ M) := by
  have Q p σ : Quote e p σ (fun _ => w.s.press φ (Emb.ofCompleted p σ))
      (pin e j₀ (gap + f.1)) (b p) (downM φ M) := by
    refine press_quote φ w.s hM (fun v hv => ?_)
    subst p
    exact (level h v).mono le_rfl (fun _ => w.s.nonneg _)
      (pin_mono e j₀ (Nat.add_le_add_right cap _)) (top v)
  exact ⟨(Q none (qbar.subtype.comp φ)).pole, fun _ _ => (Q _ _).bulk⟩

omit [Fintype J] [DecidableEq J] in
/-- The total slope of `mint` is at most the mean of the main slope. -/
theorem minted_total :
    (mint w φ b nn sm).total ≤ Emb.mean qbar w.s.val :=
  (w.s.press φ).total.tsum_eq.trans_le (w.s.mean_press_le φ)

omit [Fintype J] [DecidableEq J] in
/-- Pointwise bounds on the main slope bound the slopes of `mint`. -/
theorem minted_here
    (B : Option Nat.Primes → ℝ) (h : ∀ v : Emb qbar, w.s v ≤ B v.base)
    (p : Option Nat.Primes) (σ : K →+* completedAt p) : (mint w φ b nn sm).a p σ ≤ B p :=
  have every (v : Emb K) : w.s.press φ v ≤ B v.base := by
    obtain ⟨u, rfl⟩ := Emb.comap_surjective φ v
    exact (w.s.press_le _ _).trans (h u)
  every (Emb.ofCompleted p σ)

/-! ### Keeping zero slopes

trchoice §23.1 item 1 needs the slope of `t` to stay `0` at the places over `p`. `level`
flattens every slope to the main slope; the variants below flatten all slopes except those in a
set of slots `T` that depends only on the place, where the slope stays `0`. The ticks are still
paid in the pole variable `j₀`, which is never in `T`, at the full main slope. -/

omit [Fintype J] in
/-- The slope `a` in every variable outside `T`, and `0` on `T`. -/
def zeroOn (T : Finset J) (a : ℝ) : J → ℝ := fun j => if j ∈ T then 0 else a

omit [Fintype J] in
theorem zeroOn_nonneg {T : Finset J} {a : ℝ} (ha : 0 ≤ a) : 0 ≤ zeroOn T a := fun j => by
  unfold zeroOn
  split_ifs
  · exact le_rfl
  · exact ha

omit [Fintype J] in
theorem zeroOn_of_not_mem {T : Finset J} {j : J} (hj : j ∉ T) (a : ℝ) : zeroOn T a j = a := by
  simp [zeroOn, hj]

omit [Fintype J] in
theorem zeroOn_mono {T : Finset J} {a a' : ℝ} (h : a ≤ a') : zeroOn T a ≤ zeroOn T a' :=
  fun j => by
    unfold zeroOn
    split_ifs
    · exact le_rfl
    · exact h

/-- Flatten all slopes outside `T` to the main slope `s`, keeping the zero slopes on `T`, and
pay the ticks with poles in `w`. -/
theorem level_zero (T : Finset J) {n : ℕ} {M : Matrix X Y (Puiseux J qbar)}
    (h : Tag w e j₀ (f + w.tick n) M) (v : Emb qbar) (hz : ∀ j ∈ T, w.h v j = 0)
    (h₀ : j₀ ∉ T) :
    Quote e v.base v.cHom (zeroOn T (w.s v)) (pin e j₀ (2 * n + f.1)) (f.2 v) M := by
  have flat : w.h v ≤ zeroOn T (w.s v) := fun j => by
    unfold zeroOn
    split_ifs with hj
    · exact (hz j hj).le
    · exact w.hs v j
  refine ((h v).mono flat (zeroOn_nonneg (w.s.nonneg v)) le_rfl le_rfl).discount ?_
  intro i hi
  change 0 ≤ _ ∧ f.2 v + n * w.s v + depth _ _ (i + pin e j₀ (f.1 + n)) ≤ _
  rw [show 2 * n + f.1 = f.1 + n + n by omega, pin_add e j₀ _ n, ← add_assoc,
    depth_add_right (k := pin e j₀ n), depth_pin, zeroOn_of_not_mem h₀]
  exact ⟨add_nonneg ((h v).pole i hi) (pin_nonneg _ _ _), le_of_eq (by ring)⟩

omit [DecidableEq J] in
/-- Slopes of the form `zeroOn T y` form a closed set (openai/math `close_quote`, with zero
slots). -/
theorem close_quote_zero {K : Type} [Field K] {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq J] (T : Finset J) {p : Option Nat.Primes} {σ : K →+* completedAt p}
    {m : J → ℤ} {b : ℝ} {M : Matrix X Y (Puiseux J K)} {s : Set ℝ} {x : ℝ}
    (H : ∀ y ∈ s, Quote e p σ (zeroOn T y) m b M) (hx : x ∈ closure s) :
    Quote e p σ (zeroOn T x) m b M := by
  obtain ⟨w, hw⟩ : s.Nonempty := by
    by_contra h
    simp [Set.not_nonempty_iff_eq_empty.mp h] at hx
  have cz (j : J) : Continuous fun y : ℝ => zeroOn T y j := by
    unfold zeroOn
    split_ifs
    · exact continuous_const
    · exact continuous_id
  have ct (i : J → ℤ) :
      Continuous (fun y => fiberCost e m p σ (zeroOn T y) M i) := by
    unfold fiberCost depth
    fun_prop
  refine ⟨(H w hw).pole, fun i => ?_, fun hp t => ?_⟩
  · exact le_on_closure (fun y hy => (H y hy).bulk.single i)
      (ct i).continuousOn continuousOn_const hx
  · exact le_on_closure (fun y hy => (H y hy).bulk.range hp t)
      (continuous_finsetSum _ (fun _ _ => ct _)).continuousOn continuousOn_const hx

omit [DecidableEq J] in
/-- Descend with the infimal main slope, keeping zero slots (openai/math `press_quote`, with
zero slots; the slots depend only on the place). -/
theorem press_quote_zero [DecidableEq J] (φ : K →+* qbar) (T : Finset J) (a : Airy qbar)
    {p : Option Nat.Primes} {σ : K →+* completedAt p} {m : J → ℤ} {b : ℝ}
    {P : Matrix X Y (Puiseux J qbar)} (ok : OnM φ P)
    (H : ∀ v : Emb qbar, v.base = p → Quote e v.base v.cHom (zeroOn T (a v)) m b P) :
    Quote e p σ (zeroOn T (a.press φ (Emb.ofCompleted p σ))) m b (downM φ P) := by
  refine close_quote_zero T ?_ (csInf_mem_closure (a.nonempty_fares φ (Emb.ofCompleted p σ))
    ⟨_, a.floor_fares φ _⟩)
  rintro _ ⟨u, ⟨bu, au⟩, rfl⟩
  change u.base = p at bu
  subst p
  refine CompositeHeights.descent φ u.cHom (fun x => ?_) ?_
  · rw [Emb.norm_cHom, ← Emb.abv_comap, au, ← Emb.norm_cHom, Emb.cHom_ofCompleted]
  · rw [ok]
    exact H u rfl

omit [Fintype J] in
/-- The budget of a `Wage` with `m` units of pole allowance in `w`: slope `0` in the slots
`T p` at the places `p`, and the same slope in all other variables. -/
def paidZero (f : Wage K) (e : J → ℕ+) (j₀ : J) (m : ℕ) (T : Option Nat.Primes → Finset J) :
    GrowthBudget K e where
  m := pin e j₀ m
  m_nonneg := pin_nonneg e j₀ m
  b := f.b
  h v σ := zeroOn (T v) (f.a v σ)
  b_nonneg := f.b_nonneg
  h_nonneg v σ := zeroOn_nonneg (f.a_nonneg v σ)
  b_summable := f.b_sum
  h_summable j := by
    refine (f.a_sum.indicator {v | j ∉ T v}).congr fun v => ?_
    by_cases hv : j ∈ T v <;> simp [zeroOn, hv]

/-- **A priced matrix keeps its zero slopes over `K`.** If the slopes of `w` vanish on the
slots `T v.base` at every embedding `v`, and `j₀` is in none of them, the descended matrix
satisfies `paidZero (mint w φ b nn sm)` with `gap + f.1` units of pole allowance. -/
theorem minted_zero (T : Option Nat.Primes → Finset J) {n gap : ℕ}
    {M : Matrix X Y (Puiseux J qbar)}
    (h : Tag w e j₀ (f + w.tick n) M) (hM : OnM φ M)
    (top : ∀ v : Emb qbar, f.2 v ≤ b v.base) (cap : 2 * n ≤ gap)
    (hz : ∀ v : Emb qbar, ∀ j ∈ T v.base, w.h v j = 0) (h₀ : ∀ p, j₀ ∉ T p) :
    (paidZero (mint w φ b nn sm) e j₀ (gap + f.1) T).Full (downM φ M) := by
  have Q p σ : Quote e p σ (zeroOn (T p) (w.s.press φ (Emb.ofCompleted p σ)))
      (pin e j₀ (gap + f.1)) (b p) (downM φ M) := by
    refine press_quote_zero φ (T p) w.s hM (fun v hv => ?_)
    subst p
    exact (level_zero (T v.base) h v (hz v) (h₀ v.base)).mono le_rfl
      (zeroOn_nonneg (w.s.nonneg _)) (pin_mono e j₀ (Nat.add_le_add_right cap _)) (top v)
  exact ⟨(Q none (qbar.subtype.comp φ)).pole, fun _ _ => (Q _ _).bulk⟩

end Field

end

end SectionConjecture.LogBound.MovingGates
