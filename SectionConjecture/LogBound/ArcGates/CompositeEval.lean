import SectionConjecture.LogBound.ArcGates.Composite
import SectionConjecture.LogBound.TerminalFrames.Aligned
import SectionConjecture.LogBound.FrequencySlots.Taylor

/-!
# The evaluated composite of the two final arc steps

trchoice §23.1 item 3 and `Proof-LastGates.md` §§3–4 (`#542`, R5): the value of the composite
`arcPairUnit = T₂ · T₁` of `Composite.lean` is the actual terminal unit
`TerminalFrames.Correction.actual T₁ T₂ = unit (T₂ · keep E T₁)`, in the form used by
`Correction.collected_actual`.

* `basic_extend`: the label action extended by the identity on a passive mode slot
  (`TorusCovariance.extend p D`, `d ↦ d`) gives the same transport: `Route.basic (extend p D)`
  is `Route.basic p` tensored with the identity of the passive slot `Fin D`, reindexed. This is
  the block calculation `FrequencySlots.transport` (Fourier projectors, frames, truncated
  products and the jet translation all keep the passive index).
* `absoluteM_arcGate_of_converge`: the arc gate converges absolutely where the roots of its two
  centres do (`ArcRootsConverge`).
* `evalM_arcPairUnit`: the value of the composite is the product of the values of the two steps,
  each with the identity on the other mode slot.
* `ArcStepAligned`: the hypotheses of `arcGate_basic` for one step, kept explicit: convergence
  at both centres, based marked monomials, degrees, generator, moving roots at both ends,
  marked monomials and sheet radicals. `ArcStepAligned.basic` is `arcGate_basic`.
* `evaluated_arcPairUnit`: for the first step along `A` (code `c`, from `x` to `y`) and the
  second along `B` (code `c'`, from `y` to `y`) with `y_i = 1`, the value of the composite,
  reordered as `Λ × Fin E × Fin D`, is `slots (Route.basic (extend p D) B · (1_E ⊗ T₁))`, where
  `T₁` is the value of the first step. `T₁ · (diag(x_i^k) ⊗ 1) = Route.basic p A`
  (`evaluated_first`): the rescaling of the first modes at the start stays explicit, and the
  middle and final rescalings are identities. The marked roots at the middle are arbitrary
  (only `y_i = 1` is used); the two steps need not mark the same root there.
* `exists_actual_arcPairUnit`: the same with `T₁`, `T₂` units satisfying the hypotheses of
  `Correction.collected_actual`, and the value of the composite `(actual T₁ T₂).val`.
* `collected_evaluated_arcPairUnit`: at the receiver (`n = 2^k`, `ν 2 = 1`, `x_i = 2`), for
  routes meeting at the middle (`A.right = B.left`), the value of the composite and its
  inverse matrix are collected over the returns of the first code
  (`Correction.collected_actual` for `Correction.ofRoutes`).
* `evalM_arcPairUnit_inv`: the value of the inverse unit is the inverse of the value.
-/

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Real
open OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames
open OAI.NumberTheory.Transcendence.PolyAction (monoEval)
open ScalarGates
open TorusActions TorusCovariance
open Groups (glTens glReindex)
open Equiv (Perm)
open scoped Kronecker

set_option autoImplicit false

/-! ### The passive mode slot -/

section Passive

variable {S : Polylogarithm.Shape} {n : ℕ} [NeZero n] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (p : Matrix.GeneralLinearGroup S.Wire (ZMod n) →* Perm Λ) (ν : AbsoluteValue ℂ ℝ)
  (c : S.Code) {i : S.Q} {y y' : S.Q → ℂˣ}

/-- The order `(Fin E × Λ) × Fin D ≃ Fin E × Fin D × Λ` putting a passive slot `Fin D` between
the active mode slot and the labels. -/
def passiveOrder (Λ : Type) (D E : ℕ) : (Fin E × Λ) × Fin D ≃ Fin E × Fin D × Λ :=
  (Equiv.prodAssoc (Fin E) Λ (Fin D)).trans
    (Equiv.prodCongr (Equiv.refl (Fin E)) (Equiv.prodComm Λ (Fin D)))

omit [NeZero n] [Fintype Λ] [DecidableEq Λ] in
@[simp]
theorem passiveOrder_symm_apply (D E : ℕ) (e : Fin E) (d : Fin D) (l : Λ) :
    (passiveOrder Λ D E).symm (e, d, l) = ((e, l), d) :=
  rfl

/-- **The extended label action on a passive slot**, entrywise: `Route.basic (extend p D)`
keeps the passive index `d` and is `Route.basic p` on the rest. -/
theorem basic_extend_apply (D E : ℕ) (B : Route n i y y') (e e' : Fin E) (d d' : Fin D)
    (l l' : Λ) :
    (Route.basic (extend p D) ν c E B : Matrix (Fin E × Fin D × Λ) (Fin E × Fin D × Λ) ℂ)
        (e', d', l') (e, d, l) =
      if d' = d then (Route.basic p ν c E B : Matrix (Fin E × Λ) (Fin E × Λ) ℂ) (e', l') (e, l)
      else 0 := by
  have ht : FrequencySlots.Blocks (FrequencySlots.Blocks.step (Equiv.refl (Fin D × Λ)) E)
      (Route.basic (extend p D) ν c E B).val (Route.basic p ν c E B).val := by
    unfold Route.basic Vertex.leg
    exact FrequencySlots.transport (fun _ _ _ => rfl) E
      (IsPrimitiveRoot.coe_units_iff.mpr B.left.primitive) _ _
  exact ht d' d (e', l') (e, l)

/-- **`Route.basic` of the extended label action** is `Route.basic` tensored with the identity
of the passive slot. -/
theorem basic_extend (D E : ℕ) (B : Route n i y y') :
    (Route.basic (extend p D) ν c E B : Matrix (Fin E × Fin D × Λ) (Fin E × Fin D × Λ) ℂ) =
      ((Route.basic p ν c E B : Matrix (Fin E × Λ) (Fin E × Λ) ℂ) ⊗ₖ
        (1 : Matrix (Fin D) (Fin D) ℂ)).reindex (passiveOrder Λ D E) (passiveOrder Λ D E) := by
  ext ⟨e', d', l'⟩ ⟨e, d, l⟩
  rw [basic_extend_apply, Matrix.reindex_apply, Matrix.submatrix_apply, passiveOrder_symm_apply,
    passiveOrder_symm_apply, Matrix.kronecker_apply, Matrix.one_apply]
  split_ifs <;> simp

end Passive

/-! ### Absolute convergence of an arc gate -/

section Absolute

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {W : Type} [NormedField W]
  {σ : K →+* W} {z : L → W} {N : ℕ} [NeZero N] {A Λ : Type} [Fintype A] [DecidableEq A]
  [Fintype Λ] [DecidableEq Λ] {ζ : K} {mon : A → Puiseux L K} {deg : A → ℕ}
  {p q : ArcCentre L K}

/-- The arc gate converges absolutely where the roots of both centres do. -/
theorem absoluteM_arcGate_of_converge (D : ℕ) (P : (A × ZMod N → ZMod N) → Perm Λ)
    (T : (Unit → ZMod N) → Perm Λ) (hp : ArcRootsConverge σ z N ζ p.root mon deg)
    (hq : ArcRootsConverge σ z N ζ q.root mon deg) :
    AbsoluteM σ z (arcGate D ζ P T mon deg p q) :=
  absoluteM_arcGate σ z D (arcFrame_mem_yAbsRing hq P T) (arcFrameInv_mem_yAbsRing hp P T)
    (hp.absolute_pow N) (hp.absolute_pow_inv N) (hq.absolute_pow N) (hq.absolute_pow_inv N)

end Absolute

/-! ### The value of the composite -/

section Value

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {W : Type} [NormedField W]
  [CompleteSpace W] {σ : K →+* W} {z : L → W} {N : ℕ} [NeZero N]
  {A₁ A₂ Λ : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂] [DecidableEq A₂] [Fintype Λ]
  [DecidableEq Λ]
  (D E : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ N)
  {P₁ : (A₁ × ZMod N → ZMod N) → Perm Λ} (hP₁ : ∀ d d', P₁ (d + d') = P₁ d * P₁ d')
  {P₂ : (A₂ × ZMod N → ZMod N) → Perm Λ} (hP₂ : ∀ d d', P₂ (d + d') = P₂ d * P₂ d')
  {T : (Unit → ZMod N) → Perm Λ} (hT : ∀ d d', T (d + d') = T d * T d')
  (mon₁ : A₁ → Puiseux L K) (deg₁ : A₁ → ℕ) (mon₂ : A₂ → Puiseux L K) (deg₂ : A₂ → ℕ)
  (p m q : ArcCentre L K)

/-- The matrix of the composite. -/
theorem arcPairUnit_val :
    (arcPairUnit D E hζ hP₁ hP₂ hT mon₁ deg₁ mon₂ deg₂ p m q :
        Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K)) =
      (arcGate E ζ P₂ T mon₂ deg₂ m q ⊗ₖ (1 : Matrix (Fin D) (Fin D) (Puiseux L K))).reindex
          (slotSwap Λ D E) (slotSwap Λ D E) *
        (arcGate D ζ P₁ T mon₁ deg₁ p m ⊗ₖ (1 : Matrix (Fin E) (Fin E) (Puiseux L K))) :=
  rfl

/-- The matrix of the inverse of the composite: the two gates back, in the opposite order. -/
theorem arcPairUnit_inv_val :
    (↑(arcPairUnit D E hζ hP₁ hP₂ hT mon₁ deg₁ mon₂ deg₂ p m q)⁻¹ :
        Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K)) =
      (arcGate D ζ P₁ T mon₁ deg₁ m p ⊗ₖ (1 : Matrix (Fin E) (Fin E) (Puiseux L K))) *
        (arcGate E ζ P₂ T mon₂ deg₂ q m ⊗ₖ (1 : Matrix (Fin D) (Fin D) (Puiseux L K))).reindex
          (slotSwap Λ D E) (slotSwap Λ D E) := by
  rw [arcPairUnit, mul_inv_rev, Units.val_mul, ← map_inv, ← map_inv]
  rfl

/-- **The value of the composite** is the product of the values of the two steps, each with
the identity on the other mode slot. -/
theorem evalM_arcPairUnit (h₁ : AbsoluteM σ z (arcGate D ζ P₁ T mon₁ deg₁ p m))
    (h₂ : AbsoluteM σ z (arcGate E ζ P₂ T mon₂ deg₂ m q)) :
    evalM σ z (arcPairUnit D E hζ hP₁ hP₂ hT mon₁ deg₁ mon₂ deg₂ p m q :
        Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K)) =
      (evalM σ z (arcGate E ζ P₂ T mon₂ deg₂ m q) ⊗ₖ (1 : Matrix (Fin D) (Fin D) W)).reindex
          (slotSwap Λ D E) (slotSwap Λ D E) *
        (evalM σ z (arcGate D ζ P₁ T mon₁ deg₁ p m) ⊗ₖ (1 : Matrix (Fin E) (Fin E) W)) := by
  have k₁ := h₁.kron (absoluteM_one (X := Fin E) (σ := σ) (z := z))
  have k₂ := h₂.kron (absoluteM_one (X := Fin D) (σ := σ) (z := z))
  have k₂' : AbsoluteM σ z ((arcGate E ζ P₂ T mon₂ deg₂ m q ⊗ₖ
      (1 : Matrix (Fin D) (Fin D) (Puiseux L K))).reindex (slotSwap Λ D E) (slotSwap Λ D E)) :=
    fun _ _ => k₂ _ _
  rw [arcPairUnit_val, evalM_mul k₂' k₁, evalM_kron h₁ absoluteM_one, evalM_one,
    ← evalM_one (σ := σ) (z := z) (X := Fin D), ← evalM_kron h₂ absoluteM_one]
  rfl

/-- The value of the inverse of the composite. -/
theorem evalM_arcPairUnit_inv_val (h₁ : AbsoluteM σ z (arcGate D ζ P₁ T mon₁ deg₁ m p))
    (h₂ : AbsoluteM σ z (arcGate E ζ P₂ T mon₂ deg₂ q m)) :
    evalM σ z (↑(arcPairUnit D E hζ hP₁ hP₂ hT mon₁ deg₁ mon₂ deg₂ p m q)⁻¹ :
        Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K)) =
      (evalM σ z (arcGate D ζ P₁ T mon₁ deg₁ m p) ⊗ₖ (1 : Matrix (Fin E) (Fin E) W)) *
        (evalM σ z (arcGate E ζ P₂ T mon₂ deg₂ q m) ⊗ₖ (1 : Matrix (Fin D) (Fin D) W)).reindex
          (slotSwap Λ D E) (slotSwap Λ D E) := by
  have k₁ := h₁.kron (absoluteM_one (X := Fin E) (σ := σ) (z := z))
  have k₂ := h₂.kron (absoluteM_one (X := Fin D) (σ := σ) (z := z))
  have k₂' : AbsoluteM σ z ((arcGate E ζ P₂ T mon₂ deg₂ q m ⊗ₖ
      (1 : Matrix (Fin D) (Fin D) (Puiseux L K))).reindex (slotSwap Λ D E) (slotSwap Λ D E)) :=
    fun _ _ => k₂ _ _
  rw [arcPairUnit_inv_val, evalM_mul k₁ k₂', evalM_kron h₁ absoluteM_one, evalM_one,
    ← evalM_one (σ := σ) (z := z) (X := Fin D), ← evalM_kron h₂ absoluteM_one]
  rfl

/-- **The value of the inverse unit is the inverse of the value**, when the four gates (both
steps, both directions) converge absolutely. -/
theorem evalM_arcPairUnit_inv (h₁ : AbsoluteM σ z (arcGate D ζ P₁ T mon₁ deg₁ p m))
    (h₂ : AbsoluteM σ z (arcGate E ζ P₂ T mon₂ deg₂ m q))
    (h₁' : AbsoluteM σ z (arcGate D ζ P₁ T mon₁ deg₁ m p))
    (h₂' : AbsoluteM σ z (arcGate E ζ P₂ T mon₂ deg₂ q m)) :
    evalM σ z (↑(arcPairUnit D E hζ hP₁ hP₂ hT mon₁ deg₁ mon₂ deg₂ p m q)⁻¹ :
        Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K)) =
      (evalM σ z (arcPairUnit D E hζ hP₁ hP₂ hT mon₁ deg₁ mon₂ deg₂ p m q :
        Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K)))⁻¹ := by
  set U := arcPairUnit D E hζ hP₁ hP₂ hT mon₁ deg₁ mon₂ deg₂ p m q
  have hU : AbsoluteM σ z (U : Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E)
      (Puiseux L K)) := by
    rw [arcPairUnit_val]
    exact AbsoluteM.mul (fun _ _ => (h₂.kron absoluteM_one) _ _) (h₁.kron absoluteM_one)
  have hU' : AbsoluteM σ z ((U⁻¹ : Air L K ((Λ × Fin D) × Fin E)) :
      Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K)) := by
    rw [arcPairUnit_inv_val]
    exact AbsoluteM.mul (h₁'.kron absoluteM_one) (fun _ _ => (h₂'.kron absoluteM_one) _ _)
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← evalM_mul hU' hU, ← Units.val_mul, inv_mul_cancel, Units.val_one, evalM_one]

end Value

/-! ### The two steps in the coordinates of `Route.basic` -/

section Aligned

variable {L K : Type} [Fintype L] [Field K] [CharZero K] {W : Type} [NormedField W]
  [CompleteSpace W] {σ : K →+* W} {z : L → W} (ι : W →+* ℂ)
  {S : Polylogarithm.Shape} {n : ℕ} [NeZero n] {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : Matrix.GeneralLinearGroup S.Wire (ZMod n) →* Perm Λ) (ν : AbsoluteValue ℂ ℝ)

/-- **The data of one evaluated arc step**, aligned with a stationary route `A` for the code
`c`: the hypotheses of `arcGate_basic` on the gate data (`ζ`, `mon`, `deg`, the centres
`p → q`), kept explicit. -/
structure ArcStepAligned (c : S.Code) {i : S.Q} {y y' : S.Q → ℂˣ} (A : Route n i y y') (ζ : K)
    (mon : S.active c i → Puiseux L K) (deg : S.active c i → ℕ) (p q : ArcCentre L K) :
    Prop where
  conv_left : ArcRootsConverge σ z n ζ p.root mon deg
  conv_right : ArcRootsConverge σ z n ζ q.root mon deg
  based : ∀ e, Based (mon e)
  degree : ∀ e, deg e = e.val i
  gen : ι (σ ζ) = A.left.ζ
  root_left : ι (eval σ z p.root) = A.left.r i
  root_right : ι (eval σ z q.root) = A.right.r i
  marked : ∀ e, ι (eval σ z (mon e)) =
    monoEval e.val (Function.update (fun j => (A.left.r j : ℂ)) i 1)
  sheet_left : ∀ e, ι (eval σ z (sheetRoot n ζ (fun e => mon e * (p.root : Puiseux L K) ^ deg e) e
    : Puiseux L K)) = (actual ν c i A.left).w e
  sheet_right : ∀ e, ι (eval σ z (sheetRoot n ζ (fun e => mon e * (q.root : Puiseux L K) ^ deg e) e
    : Puiseux L K)) = (actual ν c i A.right).w e

variable {ι pc ν}

namespace ArcStepAligned

variable {c : S.Code} {i : S.Q} {y y' : S.Q → ℂˣ} {A : Route n i y y'} {ζ : K}
  {mon : S.active c i → Puiseux L K} {deg : S.active c i → ℕ} {p q : ArcCentre L K}

/-- `arcGate_basic` for an aligned step. -/
theorem basic (h : ArcStepAligned (σ := σ) (z := z) ι ν c A ζ mon deg p q) (D : ℕ)
    (hv : Radicals.Tame n ν) (hy : Small ν c i y) (hy' : Small ν c i y') :
    ((evalM σ z (arcGate D ζ (sheetAction pc c i) (translationAction pc i) mon deg p q)).map
        ι).reindex (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D)) *
        (modeScale D (y i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
      (modeScale D (y' i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) *
        (Route.basic pc ν c D A : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) :=
  arcGate_basic ι pc ν c D A h.conv_left h.conv_right h.based h.degree hv hy hy' h.gen
    h.root_left h.root_right h.marked h.sheet_left h.sheet_right

omit [CompleteSpace W] in
/-- The gate of an aligned step converges absolutely. -/
theorem absoluteM (h : ArcStepAligned (σ := σ) (z := z) ι ν c A ζ mon deg p q) (D : ℕ) :
    AbsoluteM σ z (arcGate D ζ (sheetAction pc c i) (translationAction pc i) mon deg p q) :=
  absoluteM_arcGate_of_converge D _ _ h.conv_left h.conv_right

omit [CompleteSpace W] in
/-- The gate back of an aligned step converges absolutely. -/
theorem absoluteM_back (h : ArcStepAligned (σ := σ) (z := z) ι ν c A ζ mon deg p q)
    (D : ℕ) :
    AbsoluteM σ z (arcGate D ζ (sheetAction pc c i) (translationAction pc i) mon deg q p) :=
  absoluteM_arcGate_of_converge D _ _ h.conv_right h.conv_left

end ArcStepAligned

/-! ### The composite in the order of the tapped presentation -/

section Pair

variable (ι pc ν) (c c' : S.Code) {i : S.Q} {x y : S.Q → ℂˣ} (D E : ℕ)
  (A : Route n i x y) (B : Route n i y y) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
  {mon₁ : S.active c i → Puiseux L K} {deg₁ : S.active c i → ℕ}
  {mon₂ : S.active c' i → Puiseux L K} {deg₂ : S.active c' i → ℕ} {p m q : ArcCentre L K}

/-- The order `(Λ × Fin D) × Fin E ≃ Λ × Fin E × Fin D` of the tapped presentation
(`TerminalFrames.unit`): labels, then the second mode slot, then the first. -/
def pairOrder (Λ : Type) (D E : ℕ) : (Λ × Fin D) × Fin E ≃ Λ × Fin E × Fin D :=
  (Equiv.prodAssoc Λ (Fin D) (Fin E)).trans
    (Equiv.prodCongr (Equiv.refl Λ) (Equiv.prodComm (Fin D) (Fin E)))

omit [Fintype Λ] [DecidableEq Λ] in
@[simp]
theorem pairOrder_symm_apply (l : Λ) (e : Fin E) (d : Fin D) :
    (pairOrder Λ D E).symm (l, e, d) = ((l, d), e) :=
  rfl

omit [Fintype Λ] [DecidableEq Λ] in
@[simp]
theorem slotSwap_symm_apply (l : Λ) (d : Fin D) (e : Fin E) :
    (slotSwap Λ D E).symm ((l, d), e) = ((l, e), d) :=
  rfl

/-- The value of the first step, in the coordinates `Fin D × Λ` of `Route.basic`. -/
def firstValue (ζ : K) (mon₁ : S.active c i → Puiseux L K) (deg₁ : S.active c i → ℕ)
    (p m : ArcCentre L K) : Matrix (Fin D × Λ) (Fin D × Λ) ℂ :=
  ((evalM σ z (arcGate D ζ (sheetAction pc c i) (translationAction pc i) mon₁ deg₁ p m)).map
    ι).reindex (Equiv.prodComm Λ (Fin D)) (Equiv.prodComm Λ (Fin D))

variable {c c' A B}

/-- **The first step** agrees with `Route.basic` along `A` up to the rescaling `diag((x_i)^k)` of
its modes at the start; at the middle `y_i = 1` there is no rescaling. -/
theorem evaluated_first (h₁ : ArcStepAligned (σ := σ) (z := z) ι ν c A ζ mon₁ deg₁ p m)
    (hv : Radicals.Tame n ν) (hx : Small ν c i x) (hy : Small ν c i y) (hy1 : (y i : ℂ) = 1) :
    firstValue (σ := σ) (z := z) ι pc c D ζ mon₁ deg₁ p m *
        (modeScale D (x i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
      (Route.basic pc ν c D A : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) := by
  rw [firstValue, h₁.basic (pc := pc) D hv hx hy, hy1, modeScale_one, Matrix.one_kronecker_one,
    one_mul]

/-- **The second step** is `Route.basic` along `B`: both of its ends have `y_i = 1`. -/
theorem evaluated_second (h₂ : ArcStepAligned (σ := σ) (z := z) ι ν c' B ζ mon₂ deg₂ m q)
    (hv : Radicals.Tame n ν) (hy' : Small ν c' i y) (hy1 : (y i : ℂ) = 1) :
    ((evalM σ z (arcGate E ζ (sheetAction pc c' i) (translationAction pc i) mon₂ deg₂ m q)).map
        ι).reindex (Equiv.prodComm Λ (Fin E)) (Equiv.prodComm Λ (Fin E)) =
      (Route.basic pc ν c' E B : Matrix (Fin E × Λ) (Fin E × Λ) ℂ) := by
  have h := h₂.basic (pc := pc) E hv hy' hy'
  rwa [hy1, modeScale_one, Matrix.one_kronecker_one, mul_one, one_mul] at h

/-- **The evaluated composite of the two final arc steps.** For the first step along `A`
(code `c`, from `x` to `y`) and the second along `B` (code `c'`, from `y` to `y`) with
`y_i = 1`, the value of `arcPairUnit` in the order of the tapped presentation is
`slots (T₂ (1_E ⊗ T₁))` with `T₂ = Route.basic (extend p D)` along `B` (the label action
extended by the identity on the first mode slot) and `T₁` the value of the first step. -/
theorem evaluated_arcPairUnit (h₁ : ArcStepAligned (σ := σ) (z := z) ι ν c A ζ mon₁ deg₁ p m)
    (h₂ : ArcStepAligned (σ := σ) (z := z) ι ν c' B ζ mon₂ deg₂ m q)
    (hv : Radicals.Tame n ν) (hy' : Small ν c' i y) (hy1 : (y i : ℂ) = 1) :
    ((evalM σ z (arcPairUnit D E hζ (sheetAction_add pc c i) (sheetAction_add pc c' i)
        (translationAction_add pc i) mon₁ deg₁ mon₂ deg₂ p m q :
          Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K))).map ι).reindex
        (pairOrder Λ D E) (pairOrder Λ D E) =
      TerminalFrames.slots D E
        ((Route.basic (extend pc D) ν c' E B : Matrix (Fin E × Fin D × Λ) (Fin E × Fin D × Λ) ℂ) *
          ((1 : Matrix (Fin E) (Fin E) ℂ) ⊗ₖ
            firstValue (σ := σ) (z := z) ι pc c D ζ mon₁ deg₁ p m)) := by
  rw [evalM_arcPairUnit D E hζ _ _ _ mon₁ deg₁ mon₂ deg₂ p m q (h₁.absoluteM (pc := pc) D)
      (h₂.absoluteM (pc := pc) E), Matrix.map_mul, Matrix.reindex_apply,
    ← Matrix.submatrix_mul_equiv _ _ _ (pairOrder Λ D E).symm, slots_mul, basic_extend,
    ← evaluated_second ι pc ν E h₂ hv hy' hy1]
  congr 1
  · ext ⟨l', e', d'⟩ ⟨l, e, d⟩
    simp only [TerminalFrames.slots, Matrix.submatrix_apply, Matrix.reindex_apply,
      Matrix.map_apply, Matrix.kronecker_apply, pairOrder_symm_apply, slotSwap_symm_apply,
      passiveOrder_symm_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [map_mul]
    congr 1
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  · ext ⟨l', e', d'⟩ ⟨l, e, d⟩
    simp only [TerminalFrames.slots, Matrix.submatrix_apply, Matrix.map_apply,
      Matrix.kronecker_apply, pairOrder_symm_apply, firstValue, Matrix.reindex_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
    rw [map_mul, mul_comm]
    congr 1
    simp only [Matrix.one_apply]
    split_ifs <;> simp

/-- The rescaling `diag((x_i)^k) ⊗ 1` of the first modes, as a unit. -/
def modeScaleUnit (D : ℕ) (a : ℂˣ) : Matrix.GeneralLinearGroup (Fin D × Λ) ℂ where
  val := modeScale D (a : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)
  inv := modeScale D (a : ℂ)⁻¹ ⊗ₖ (1 : Matrix Λ Λ ℂ)
  val_inv := by
    rw [← Matrix.mul_kronecker_mul, modeScale_mul, mul_inv_cancel₀ a.ne_zero, modeScale_one,
      mul_one, Matrix.one_kronecker_one]
  inv_val := by
    rw [← Matrix.mul_kronecker_mul, modeScale_mul, inv_mul_cancel₀ a.ne_zero, modeScale_one,
      mul_one, Matrix.one_kronecker_one]

/-- **The composite as the actual terminal unit.** With `T₁` the value of the first step
(a unit, agreeing with `Route.basic` along `A` up to `diag((x_i)^k)` at the start) and
`T₂ = Route.basic (extend p D)` along `B`, the value of the composite in the order of the tapped
presentation is `TerminalFrames.Correction.actual T₁ T₂`, and the value of its inverse is the
inverse of that unit. These are the hypotheses of `Correction.collected_actual`. -/
theorem exists_actual_arcPairUnit
    (h₁ : ArcStepAligned (σ := σ) (z := z) ι ν c A ζ mon₁ deg₁ p m)
    (h₂ : ArcStepAligned (σ := σ) (z := z) ι ν c' B ζ mon₂ deg₂ m q)
    (hv : Radicals.Tame n ν) (hx : Small ν c i x) (hy : Small ν c i y) (hy' : Small ν c' i y)
    (hy1 : (y i : ℂ) = 1) :
    ∃ (T₁ : Matrix.GeneralLinearGroup (Fin D × Λ) ℂ)
      (T₂ : Matrix.GeneralLinearGroup (Fin E × Fin D × Λ) ℂ),
      (T₁ : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) * (modeScale D (x i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ)) =
          (Route.basic pc ν c D A : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) ∧
        (T₂ : Matrix (Fin E × Fin D × Λ) (Fin E × Fin D × Λ) ℂ) =
          (Route.basic (extend pc D) ν c' E B :
            Matrix (Fin E × Fin D × Λ) (Fin E × Fin D × Λ) ℂ) ∧
        ((evalM σ z (arcPairUnit D E hζ (sheetAction_add pc c i) (sheetAction_add pc c' i)
            (translationAction_add pc i) mon₁ deg₁ mon₂ deg₂ p m q :
              Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K))).map ι).reindex
            (pairOrder Λ D E) (pairOrder Λ D E) = (TerminalFrames.Correction.actual T₁ T₂).val ∧
        ((evalM σ z (↑(arcPairUnit D E hζ (sheetAction_add pc c i) (sheetAction_add pc c' i)
            (translationAction_add pc i) mon₁ deg₁ mon₂ deg₂ p m q)⁻¹ :
              Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K))).map ι).reindex
            (pairOrder Λ D E) (pairOrder Λ D E) = (TerminalFrames.Correction.actual T₁ T₂).inv := by
  set U := arcPairUnit D E hζ (sheetAction_add pc c i) (sheetAction_add pc c' i)
    (translationAction_add pc i) mon₁ deg₁ mon₂ deg₂ p m q
  have hF := evaluated_first ι pc ν D h₁ hv hx hy hy1
  refine ⟨Route.basic pc ν c D A * (modeScaleUnit D (x i))⁻¹, Route.basic (extend pc D) ν c' E B,
    ?_, rfl, ?_⟩
  · rw [Units.val_mul, mul_assoc]
    change _ * ((modeScaleUnit D (x i))⁻¹.val * (modeScaleUnit D (x i)).val) = _
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hT₁ : ((Route.basic pc ν c D A * (modeScaleUnit D (x i))⁻¹ :
      Matrix.GeneralLinearGroup (Fin D × Λ) ℂ) : Matrix (Fin D × Λ) (Fin D × Λ) ℂ) =
      firstValue (σ := σ) (z := z) ι pc c D ζ mon₁ deg₁ p m := by
    rw [Units.val_mul, ← hF, mul_assoc]
    change _ * ((modeScaleUnit D (x i)).val * (modeScaleUnit D (x i))⁻¹.val) = _
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  set T := TerminalFrames.Correction.actual (Route.basic pc ν c D A * (modeScaleUnit D (x i))⁻¹)
    (Route.basic (extend pc D) ν c' E B)
  have hval : ((evalM σ z (U : Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E)
      (Puiseux L K))).map ι).reindex (pairOrder Λ D E) (pairOrder Λ D E) = T.val := by
    rw [evaluated_arcPairUnit ι pc ν D E hζ h₁ h₂ hv hy' hy1, ← hT₁]
    rfl
  refine ⟨hval, ?_⟩
  have hU : AbsoluteM σ z (U : Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E)
      (Puiseux L K)) := by
    rw [arcPairUnit_val]
    exact AbsoluteM.mul (fun _ _ => ((h₂.absoluteM (pc := pc) E).kron absoluteM_one) _ _)
      ((h₁.absoluteM (pc := pc) D).kron absoluteM_one)
  have hU' : AbsoluteM σ z ((U⁻¹ : Air L K ((Λ × Fin D) × Fin E)) :
      Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K)) := by
    rw [arcPairUnit_inv_val]
    exact AbsoluteM.mul ((h₁.absoluteM_back (pc := pc) D).kron absoluteM_one)
      (fun _ _ => ((h₂.absoluteM_back (pc := pc) E).kron absoluteM_one) _ _)
  have hone : ((evalM σ z ((U⁻¹ : Air L K ((Λ × Fin D) × Fin E)) :
      Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K))).map ι).reindex
        (pairOrder Λ D E) (pairOrder Λ D E) * T.val = 1 := by
    rw [← hval, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      ← Matrix.map_mul, ← evalM_mul hU' hU, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      evalM_one, Matrix.map_one _ (map_zero ι) (map_one ι), Matrix.submatrix_one_equiv]
  calc _ = ((evalM σ z ((U⁻¹ : Air L K ((Λ × Fin D) × Fin E)) :
        Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K))).map ι).reindex
          (pairOrder Λ D E) (pairOrder Λ D E) * (T.val * T.inv) := by rw [T.val_inv, mul_one]
    _ = T.inv := by rw [← mul_assoc, hone, one_mul]

end Pair

end Aligned

/-! ### Collected at the receiver -/

section Receiver

open LocalWeights LocalWeights.UltrametricAbsoluteValue LocalTaylor

variable [HasFullValueGroup] {L K : Type} [Fintype L] [Field K] [CharZero K] {W : Type}
  [NormedField W] [CompleteSpace W] {σ : K →+* W} {z : L → W} (ι : W →+* ℂ)
  {S : Polylogarithm.Shape} {k : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ]
  (pc : Matrix.GeneralLinearGroup S.Wire (ZMod (2 ^ k)) →* Perm Λ)

open scoped Classical in
/-- **The evaluated composite is collected.** At the receiver (`n = 2^k`, `ν 2 = 1`), for the
first step along `A` from `x` (`x_i = 2`) to `y` (`y_i = 1`) and the second along `B` from `y`
to `y`, meeting at the middle (`A.right = B.left`), the value of the composite of the two final
arc steps and the value of its inverse, in the order of the tapped presentation, are collected
over the returns of the first code. This is `Correction.collected_actual` for
`Correction.ofRoutes c' A B`. -/
theorem collected_evaluated_arcPairUnit {c c' : S.Code} {i : S.Q} {x y : S.Q → ℂˣ} (D E : ℕ)
    {A : Route (2 ^ k) i x y} {B : Route (2 ^ k) i y y} (hAB : A.right = B.left) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 ^ k)) {mon₁ : S.active c i → Puiseux L K}
    {deg₁ : S.active c i → ℕ} {mon₂ : S.active c' i → Puiseux L K} {deg₂ : S.active c' i → ℕ}
    {p m q : ArcCentre L K}
    (h₁ : ArcStepAligned (σ := σ) (z := z) ι ν c A ζ mon₁ deg₁ p m)
    (h₂ : ArcStepAligned (σ := σ) (z := z) ι ν c' B ζ mon₂ deg₂ m q)
    (odd : ν (2 : ℂ) = 1) (hx : Small ν c i x) (hy : Small ν c i y) (hy' : Small ν c' i y)
    (two : (x i : ℂ) = 2) (one : (y i : ℂ) = 1) :
    Collected (IntegralFrames.action pc c i)
        (((evalM σ z (arcPairUnit D E hζ (sheetAction_add pc c i) (sheetAction_add pc c' i)
            (translationAction_add pc i) mon₁ deg₁ mon₂ deg₂ p m q :
              Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K))).map ι).reindex
            (pairOrder Λ D E) (pairOrder Λ D E)) ∧
      Collected (IntegralFrames.action pc c i)
        (((evalM σ z (↑(arcPairUnit D E hζ (sheetAction_add pc c i) (sheetAction_add pc c' i)
            (translationAction_add pc i) mon₁ deg₁ mon₂ deg₂ p m q)⁻¹ :
              Matrix ((Λ × Fin D) × Fin E) ((Λ × Fin D) × Fin E) (Puiseux L K))).map ι).reindex
            (pairOrder Λ D E) (pairOrder Λ D E)) := by
  have hv : Radicals.Tame (2 ^ k) ν := Or.inr ⟨ultrametric, IntegralFrames.tame k odd⟩
  obtain ⟨T₁, T₂, hT₁, hT₂, hval, hinv⟩ :=
    exists_actual_arcPairUnit ι pc ν D E hζ h₁ h₂ hv hx hy hy' one
  rw [hval, hinv]
  exact TerminalFrames.Correction.collected_actual
    (TerminalFrames.Correction.ofRoutes (k := k) c' A B hAB odd hx hy hy' two one)
    (TerminalFrames.Correction.aligned_ofRoutes c' A B hAB odd hx hy hy' two one) pc hT₁ hT₂

end Receiver

end

end SectionConjecture.LogBound.ArcGates
