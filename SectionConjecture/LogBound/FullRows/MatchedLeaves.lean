import SectionConjecture.LogBound.FullRows.CompiledMinus

/-!
# The arc and common leaves at the issued tuple

Part of #2101 (package F of #2098), for the receiver of #2130. By
`blueprint/Proof-InternalSpecialization.md` §1 and `blueprint/Proof-OrdinaryRun.md` §14
(trmark.tex 306–334, trmean.tex 197–274), at the issued tuple the arc negative row and the matched
common internal row have the same leaves after relabelling the ports, so they have one internal
array. The leaf gates of a compiled reading at a receiver must be the frozen units of the gates of a
full row: the hypothesis `hV` of `FullRows.compiled_minus_eq_marked` and of
`FullRows.compiled_positiveAt`.

Here the two calculations are compared on one register `R`. At each window `k` each calculation has
its own coefficient field `K k`, variables `J k`, ports `P k` and gates, since the blocks may vary
with the window; only their frozen units on `R` are compared. The equality of the frozen units of
the arc row and of the matched common row, at the issued tuple, is an input: it comes from the joint
construction of the paired point gates (#2119 with #2130).

* `FullRows.unitGate`: the gate with given evaluated units on the good windows and the identity
  elsewhere; `unitGate_matrix`.
* `FullRows.Leaves`: the leaves of one calculation at the receiver; `Leaves.unit`, its frozen units.
* `Leaves.gates`: its leaf gates, with the identity on the clipping letter; `Leaves.gates_matrix`
  (the hypothesis `hV` for this calculation).
* `Leaves.Matched`: equal frozen units of two calculations on the good windows.
* `Leaves.Matched.gates_matrix`: the leaf gates of one calculation are the frozen units of the
  other (the arc `hV` from the common leaf gates); `Leaves.Matched.gates_eq`: the two calculations
  have the same leaf gates, hence one internal array.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation
open scoped Classical

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {ι : Type} {W : ValuedEnvironment ι}
  {R : Reg ι}

/-- **The gate of evaluated units.** On the windows `k` in `good` the matrix is `U k`, elsewhere the
identity. Its common local bound is a constant `c` for which `U k` and its inverse have the local
bound `c / W.t k` on eventually all windows, as in `frozenGate`. -/
def unitGate (W : ValuedEnvironment ι) (R : Reg ι) (U : ∀ k, (Matrix (R k) (R k) ℂ)ˣ)
    (good : ι → Prop)
    (hb : ∃ c : ℝ, ∀ᶠ k in W.U, good k ∧
      MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t k) (U k).val ∧
      MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t k) (U k).inv) :
    ValuedAction.Gate W R where
  matrix k := if good k then U k else 1
  bounds := by
    obtain ⟨c, hc⟩ := hb
    refine ⟨c, hc.mono fun k ⟨hk, h₁, _⟩ => ?_, hc.mono fun k ⟨hk, _, h₂⟩ => ?_⟩
    · rw [ite_eq_left hk]
      exact h₁
    · rw [ite_eq_left hk]
      exact h₂

/-- On a good window, the gate is the given unit. -/
theorem unitGate_matrix (U : ∀ k, (Matrix (R k) (R k) ℂ)ˣ) (good : ι → Prop) (hb) {k : ι}
    (hk : good k) : (unitGate W R U good hb).matrix k = U k :=
  ite_eq_left hk

/-- Two gates of evaluated units agree if their units agree on the good windows. -/
theorem unitGate_congr {U U' : ∀ k, (Matrix (R k) (R k) ℂ)ˣ} {good good' : ι → Prop} (hb hb')
    (hg : good = good') (h : ∀ k, good k → U k = U' k) :
    unitGate W R U good hb = unitGate W R U' good' hb' := by
  subst hg
  have hm : (unitGate W R U good hb).matrix = (unitGate W R U' good hb').matrix := by
    funext k
    by_cases hk : good k
    · rw [unitGate_matrix _ _ _ hk, unitGate_matrix _ _ _ hk, h k hk]
    · change (if good k then U k else 1) = if good k then U' k else 1
      rw [ite_eq_right hk, ite_eq_right hk]
  cases h₁ : unitGate W R U good hb
  cases h₂ : unitGate W R U' good hb'
  rw [h₁, h₂] at hm
  cases hm
  rfl

/-- **The leaves of one calculation at the receiver.** At each window `k`: the coefficient field
`K k` with its embedding `σ k`, the variables `J k` with the tuple `y k`, the ports `P k` relabelled
from the register `R` along `rel k`, and the gate `G k a` of every letter `a` (the gate of its
atom), converging absolutely with its inverse at the tuple on the good windows. -/
structure Leaves (R : Reg ι) (α : Type) where
  /-- The coefficient field at each window. -/
  K : ι → Type
  [field : ∀ k, Field (K k)]
  /-- The variables at each window. -/
  J : ι → Type
  [fintype : ∀ k, Fintype (J k)]
  /-- The ports at each window. -/
  P : ι → Type
  [fintypeP : ∀ k, Fintype (P k)]
  [decP : ∀ k, DecidableEq (P k)]
  /-- The embedding of the coefficients. -/
  σ : ∀ k, K k →+* ℂ_[p]
  /-- The tuple. -/
  y : ∀ k, J k → ℂ_[p]
  /-- The ports relabelled from the register. -/
  rel : ∀ k, R k ≃ P k
  /-- The gate of each letter. -/
  G : ∀ k, α → (Matrix (P k) (P k) (Puiseux (J k) (K k)))ˣ
  /-- The good windows. -/
  good : ι → Prop
  conv : ∀ k, good k → ∀ a, AbsoluteM (σ k) (y k) (G k a).val
  conv' : ∀ k, good k → ∀ a, AbsoluteM (σ k) (y k) (G k a).inv

namespace Leaves

attribute [instance] field fintype fintypeP decP

variable {α : Type} (A : Leaves (p := p) R α) (E : ι → LocalPriceExtension p)

/-- The frozen unit of the letter `a` on a good window, relabelled to the register. -/
def unit (k : ι) (hk : A.good k) (a : α) : (Matrix (R k) (R k) ℂ)ˣ :=
  frozenUnit (E k) (A.σ k) (A.y k) (A.rel k) (A.G k a) (A.conv k hk a) (A.conv' k hk a)

/-- The evaluated units of the letter `a`: the frozen unit on the good windows. -/
def units (a : α) (k : ι) : (Matrix (R k) (R k) ℂ)ˣ :=
  if hk : A.good k then A.unit E k hk a else 1

/-- The local bounds of the frozen units of every letter, on eventually all windows. -/
def Bounded : Prop :=
  ∀ a, ∃ c : ℝ, ∀ᶠ k in W.U, ∃ hk : A.good k,
    MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t k) (A.unit E k hk a).val ∧
    MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t k) (A.unit E k hk a).inv

theorem bounds_units {A : Leaves (p := p) R α} {E : ι → LocalPriceExtension p}
    (hb : A.Bounded (W := W) E) (a : α) :
    ∃ c : ℝ, ∀ᶠ k in W.U, A.good k ∧
      MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t k) (A.units E a k).val ∧
      MatrixHeight.LocalBound (.fin valuationPlace) (c / W.t k) (A.units E a k).inv := by
  obtain ⟨c, hc⟩ := hb a
  refine ⟨c, hc.mono fun k ⟨hk, h₁, h₂⟩ => ⟨hk, ?_, ?_⟩⟩
  · rw [units, dite_eq_left hk]
    exact h₁
  · rw [units, dite_eq_left hk]
    exact h₂

/-- **The leaf gates of the calculation**: the identity on the clipping letter `o`, and on every
other letter the frozen units on the good windows. -/
def gates (hb : A.Bounded (W := W) E) (o a : α) : ValuedAction.Gate W R :=
  if a = o then ValuedAction.Gate.identity W R else
    unitGate W R (A.units E a) A.good (bounds_units hb a)

/-- The clipping letter has the identity gate. -/
theorem gates_clip (hb : A.Bounded (W := W) E) (o : α) :
    A.gates E hb o o = ValuedAction.Gate.identity W R :=
  ite_eq_left rfl

/-- **On a good window, every leaf gate is the frozen unit of its gate** (the hypothesis `hV` of
`FullRows.compiled_minus_eq_marked`), provided the clipping letter has the identity gate there. -/
theorem gates_matrix (hb : A.Bounded (W := W) E) (o : α) {k : ι} (hk : A.good k)
    (hG : A.G k o = 1) (a : α) : (A.gates E hb o a).matrix k = A.unit E k hk a := by
  unfold gates
  split_ifs with ha
  · subst ha
    exact (frozenUnit_eq_one (E k) (A.σ k) (A.y k) (A.rel k) _ _ _ hG).symm
  · rw [unitGate_matrix _ _ _ hk, units, dite_eq_left hk]

/-- **Matched leaves**: two calculations with the same good windows whose frozen units agree on
them, letter by letter, on the common register. For the arc row and the matched common row at the
issued tuple (Proof-InternalSpecialization §1), this is the input from the joint construction of the
paired point gates. -/
structure Matched (A C : Leaves (p := p) R α) (E : ι → LocalPriceExtension p) : Prop where
  good : A.good = C.good
  unit : ∀ k (hk : A.good k) a, A.unit E k hk a = C.unit E k (good ▸ hk) a

namespace Matched

variable {A C : Leaves (p := p) R α} {E : ι → LocalPriceExtension p}

/-- Matched leaves have the same evaluated units. -/
theorem units (h : A.Matched C E) (a : α) : A.units E a = C.units E a := by
  funext k
  by_cases hk : A.good k
  · rw [Leaves.units, Leaves.units, dite_eq_left hk, dite_eq_left (h.good ▸ hk), h.unit k hk a]
  · rw [Leaves.units, Leaves.units, dite_eq_right hk, dite_eq_right (h.good ▸ hk)]

/-- The local bounds pass to matched leaves. -/
theorem bounded (h : A.Matched C E) (hb : C.Bounded (W := W) E) : A.Bounded (W := W) E := by
  intro a
  obtain ⟨c, hc⟩ := hb a
  refine ⟨c, hc.mono fun k ⟨hk, h₁, h₂⟩ => ?_⟩
  have hk' : A.good k := h.good ▸ hk
  refine ⟨hk', ?_⟩
  rw [h.unit k hk' a]
  exact ⟨h₁, h₂⟩

/-- **The two calculations have the same leaf gates**, hence one internal array
(Proof-OrdinaryRun §14). -/
theorem gates_eq (h : A.Matched C E) (hA : A.Bounded (W := W) E) (hC : C.Bounded (W := W) E)
    (o : α) : A.gates E hA o = C.gates E hC o := by
  funext a
  unfold gates
  split_ifs
  · rfl
  · exact unitGate_congr _ _ h.good fun k _ => congrFun (h.units a) k

/-- **The `hV` of one calculation from the leaf gates of the other**: on a good window, the leaf
gates of the common calculation are the frozen units of the gates of the arc row, provided the
clipping letter has the identity gate there. -/
theorem gates_matrix (h : A.Matched C E) (hC : C.Bounded (W := W) E) (o : α) {k : ι}
    (hk : A.good k) (hG : A.G k o = 1) (a : α) :
    (C.gates E hC o a).matrix k = A.unit E k hk a := by
  rw [← h.gates_eq (h.bounded hC) hC o]
  exact Leaves.gates_matrix A E _ o hk hG a

end Matched

end Leaves

end

end SectionConjecture.LogBound.FullRows
