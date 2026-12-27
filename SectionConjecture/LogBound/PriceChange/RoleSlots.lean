import SectionConjecture.LogBound.InverseChart.Tangent
import SectionConjecture.LogBound.MovingGates.CommonChange
import SectionConjecture.LogBound.ReceiverRamp.Slots
import SectionConjecture.LogBound.PriceRows.ArchScores

/-!
# Slots of the common and arc prescriptions

Trsync 33–49, trchoice 6–10 and Proof-OrdinaryRun §§1 and 7.
Use the increment coordinates of the fixed chart, the two ramp
endpoints and one scalar auxiliary argument. The arc adjoins a
time and one correction per increment. Neither the alphabet nor
the assignment of its roles depends on the number of markings
or on the values of the sampled angles.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.RoleSlots

noncomputable section

open OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open VolumeComparison Puiseux Arith MovingGates RowLaws PriceRows
open scoped Classical

/-- Ordinary slots for the common calculation. -/
abbrev R₀ (Δ : Type) := Δ ⊕ Bool ⊕ Unit

/-- Time and the individual errors precede the common ordinary slots. -/
abbrev R₁ (Δ : Type) := Option Δ ⊕ R₀ Δ

/-- The private part indexes the scalar cusp, moving cusp and sampling axis. -/
abbrev Common (Δ : Type) := Option Bool ⊕ R₀ Δ

/-- This order lets the corrected chart use `Axes.right` directly. -/
abbrev Arc (Δ : Type) := Option Δ ⊕ Common Δ

variable {Δ : Type}

def moving : Bool ↪ Common Δ :=
  Function.Embedding.some.trans Function.Embedding.inl

def scalar : Bool ↪ Common Δ where
  toFun
    | false => .inl none
    | true => .inr (.inr (.inr ()))
  inj' := by rintro (_ | _) (_ | _) h <;> first | rfl | cases h

def perturb : Δ ↪ Common Δ :=
  Function.Embedding.inl.trans Function.Embedding.inr

def deep : Common Δ := .inr (.inr (.inl false))

def ramp : Common Δ := .inr (.inr (.inl true))

def shared : Common Δ ↪ Arc Δ := Function.Embedding.inr

def time : Arc Δ := .inl none

def err : Δ ↪ Arc Δ := Function.Embedding.some.trans Function.Embedding.inl

theorem time_not_error : (time : Arc Δ) ∉ Set.range err := by
  rintro ⟨x, h⟩
  cases h

theorem time_not_shared (y : Common Δ) : time ≠ shared y := by
  intro h
  cases h

theorem deep_ne_ramp : (deep : Common Δ) ≠ ramp := by
  intro h
  cases h

/-- Input `t` and `err` for the correction in the additional variables alone. -/
theorem extra_separation : (none : Option Δ) ∉ Set.range (some : Δ → Option Δ) := by
  simp

def axes : Axes (Common Δ) where
  cusp := moving false
  sigma := moving true
  ne := moving.injective.ne (by decide)

theorem perturb_free [Fintype Δ] (i : Δ) : perturb i ∈ axes.free := by
  rw [Axes.mem_free]
  constructor <;> intro h <;> cases h

theorem arc_perturb_free [Fintype Δ] (i : Δ) :
    shared (perturb i) ∈ (axes.right (Option Δ)).free :=
  axes.inr_free _ (perturb_free i)

theorem arc_time_free [Fintype Δ] :
    (time : Arc Δ) ∈ (axes.right (Option Δ)).free :=
  axes.inl_free _

theorem arc_error_free [Fintype Δ] (i : Δ) :
    err i ∈ (axes.right (Option Δ)).free :=
  axes.inl_free _

/-- The substitutions only need the moving axes and the increments.
Omitting the unused ramp and scalar slots keeps their depths outside
the passive argument tests in `issuedWire_issued`. -/
def wire : Bool ⊕ Δ ↪ Common Δ :=
  Function.Embedding.some.sumMap Function.Embedding.inl

def arcWire : Option Δ ⊕ (Bool ⊕ Δ) ↪ Arc Δ :=
  (Function.Embedding.refl _).sumMap wire

def wireAxes : Axes (Bool ⊕ Δ) where
  cusp := .inl false
  sigma := .inl true
  ne := by intro h; cases h

theorem wire_free [Fintype Δ] (x : Δ) : Sum.inr x ∈ wireAxes.free := by
  rw [Axes.mem_free]
  constructor <;> intro h <;> cases h

theorem wire_axis (b : Bool) : wire (.inl b) = moving (Δ := Δ) b := rfl

theorem wire_perturb (x : Δ) : wire (.inr x) = perturb x := rfl

theorem arcWire_shared (x : Bool ⊕ Δ) :
    arcWire (.inr x) = shared (wire x) := rfl

theorem arcWire_time : arcWire (.inl none) = (time : Arc Δ) := rfl

theorem arcWire_err (x : Δ) : arcWire (.inl (some x)) = err x := rfl

theorem wire_omit_ramps :
    (deep : Common Δ) ∉ Set.range wire ∧ (ramp : Common Δ) ∉ Set.range wire := by
  constructor <;> rintro ⟨x | x, h⟩ <;> cases h

section Counts

variable (Δ : Type) [Fintype Δ]

theorem card_R₀ : Fintype.card (R₀ Δ) = Fintype.card Δ + 3 := by
  simp [R₀, Fintype.card_sum]

theorem card_R₁ : Fintype.card (R₁ Δ) = 2 * Fintype.card Δ + 4 := by
  change Fintype.card (Option Δ ⊕ R₀ Δ) = _
  rw [Fintype.card_sum, Fintype.card_option, card_R₀]
  omega

theorem card_common : Fintype.card (Common Δ) = Fintype.card Δ + 6 := by
  change Fintype.card (Option Bool ⊕ R₀ Δ) = _
  rw [Fintype.card_sum, Fintype.card_option, Fintype.card_bool, card_R₀]
  omega

theorem card_arc : Fintype.card (Arc Δ) = 2 * Fintype.card Δ + 7 := by
  change Fintype.card (Option Δ ⊕ Common Δ) = _
  rw [Fintype.card_sum, Fintype.card_option, card_common]
  omega

end Counts

/-- The selected independent parameters inject into the original fixed
list. This pays for both angular dimensions and both variable counts. -/
theorem parameter_bounds {k R σ : Type} [Field k] [CommRing R] [Algebra k R] [Finite σ]
    {q : R →ₐ[k] k} {u : σ → R} (ν : InverseChart.Parameters q u) :
    Fintype.card (R₀ ν.J) ≤ Nat.card σ + 3 ∧
    Fintype.card (R₁ ν.J) ≤ 2 * Nat.card σ + 4 ∧
    Fintype.card (Common ν.J) ≤ Nat.card σ + 6 ∧
    Fintype.card (Arc ν.J) ≤ 2 * Nat.card σ + 7 := by
  have h := Nat.card_le_card_of_injective _ ν.injective
  rw [Nat.card_eq_fintype_card] at h
  rw [card_R₀, card_R₁, card_common, card_arc]
  omega

/-- The numerical count hypothesis in a fixed physical price envelope. -/
theorem format_bound {k R σ : Type} [Field k] [CommRing R] [Algebra k R] [Finite σ]
    {q : R →ₐ[k] k} {u : σ → R} (ν : InverseChart.Parameters q u)
    {F : ℝ} (hF : 2 * (Nat.card σ : ℝ) + 7 ≤ F) :
    (Fintype.card (Common ν.J) : ℝ) ≤ F ∧ (Fintype.card (Arc ν.J) : ℝ) ≤ F := by
  have ha : (Fintype.card (Arc ν.J) : ℝ) ≤ F := by
    apply le_trans _ hF
    exact_mod_cast (parameter_bounds ν).2.2.2
  exact ⟨(Nat.cast_le.mpr (Fintype.card_le_of_embedding shared)).trans ha, ha⟩

/-- A fixed pair of cusp orders and a common dyadic level for ramp and time. -/
structure Orders where
  em : ℕ+
  es : ℕ+
  level : ℕ

namespace Orders

variable (q : Orders)

def mesh : ℕ+ := ⟨2 ^ q.level, by positivity⟩

def common : Common Δ → ℕ+
  | .inl none => q.es
  | .inl (some false) => q.em
  | .inl (some true) => 1
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => q.mesh
  | .inr (.inr (.inr _)) => 1

def extra : Option Δ → ℕ+
  | none => q.mesh
  | some _ => 1

def arc : Arc Δ → ℕ+ := Sum.elim q.extra q.common

theorem arc_shared (y : Common Δ) : q.arc (shared y) = q.common y := rfl

theorem wire_orders :
    (q.arc ∘ (arcWire (Δ := Δ))) = Sum.elim q.extra (q.common ∘ wire) := by
  funext x
  cases x <;> rfl

theorem perturb_order (x : Δ) : q.common (perturb x) = 1 := rfl

theorem error_order (x : Δ) : q.arc (err x) = 1 := rfl

theorem scalar_order (b : Bool) :
    q.common (scalar (Δ := Δ) b) = if b then 1 else q.es := by
  cases b <;> rfl

theorem common_axes :
    q.common (axes (Δ := Δ)).cusp = q.em ∧ q.common (axes (Δ := Δ)).sigma = 1 :=
  ⟨rfl, rfl⟩

theorem arc_axes :
    q.arc ((axes (Δ := Δ)).right (Option Δ)).cusp = q.em ∧
      q.arc ((axes (Δ := Δ)).right (Option Δ)).sigma = 1 :=
  ⟨rfl, rfl⟩

def step (b : ℕ) : ℕ := 2 ^ (q.level - b)

theorem step_pos (b : ℕ) : 0 < (q.step b : ℤ) := by
  unfold step
  positivity

theorem step_spec {b : ℕ} (hb : b ≤ q.level) : 2 ^ b * q.step b = (q.mesh : ℕ) := by
  change 2 ^ b * 2 ^ (q.level - b) = (2 : ℕ) ^ q.level
  rw [← pow_add, Nat.add_sub_of_le hb]

/-- The exponents used for both ramp endpoints and the arc time root
all project from the nominated mesh to the band's own degree. -/
theorem exponents {b : ℕ} (hb : b ≤ q.level) :
    2 ^ b * q.step b = (q.common (deep (Δ := Δ)) : ℕ) ∧
    2 ^ b * q.step b = (q.common (ramp (Δ := Δ)) : ℕ) ∧
    2 ^ b * q.step b = (q.arc (shared (deep (Δ := Δ))) : ℕ) ∧
    2 ^ b * q.step b = (q.arc (shared (ramp (Δ := Δ))) : ℕ) ∧
    2 ^ b * q.step b = (q.arc (time (Δ := Δ)) : ℕ) :=
  ⟨q.step_spec hb, q.step_spec hb, q.step_spec hb, q.step_spec hb, q.step_spec hb⟩

/-- Select the upper level before evaluating any one label. -/
def ofBands {I : Type} [Fintype I] (em es : ℕ+) (b : I → ℕ) : Orders :=
  ⟨em, es, Finset.univ.sup b⟩

theorem ofBands_level {I : Type} [Fintype I] (em es : ℕ+) (b : I → ℕ) (i : I) :
    b i ≤ (ofBands em es b).level :=
  Finset.le_sup (f := b) (Finset.mem_univ i)

end Orders

namespace Orders

variable (q : Orders) {p : Nat.Primes} {b : ℕ} (hb : b ≤ q.level)
    (z : Arc Δ → completedAt (some p))
    (hl : z (shared deep) ≠ 0) (hr : z (shared ramp) ≠ 0)
    {g₀ : Common Δ → ℝ} {g₁ : Arc Δ → ℝ}
    (h₀ : ∀ i, ‖z (shared i)‖ < rad q.common g₀ i)
    (h₁ : ∀ i, ‖z i‖ < rad q.arc g₁ i)

/-- Restrict a corrected tuple to its common coordinates. -/
def commonRamp : ReceiverRamp.Ramp (Common Δ) p (2 ^ b) where
  z := z ∘ shared
  e := q.common
  g := g₀
  u₀ := deep
  u := ramp
  j := q.step b
  hj₀ := q.step_spec hb
  hj := q.step_spec hb
  hu₀ := hl
  hu := hr
  strict := h₀

def arcRamp : ReceiverRamp.Ramp (Arc Δ) p (2 ^ b) where
  z := z
  e := q.arc
  g := g₁
  u₀ := shared deep
  u := shared ramp
  j := q.step b
  hj₀ := q.step_spec hb
  hj := q.step_spec hb
  hu₀ := hl
  hu := hr
  strict := h₁

/-- Common and arc radii tests may use different slope bounds.
Both ramps read the same two marked endpoints at the receiver. -/
theorem ramp_matches :
    (q.commonRamp hb z hl hr h₀).Matches (q.arcRamp hb z hl hr h₁) :=
  ⟨rfl, rfl⟩

theorem time_order :
    2 ^ b * q.step b = ((q.arcRamp hb z hl hr h₁).e time : ℕ) :=
  q.step_spec hb

end Orders

/-- Positions carrying the ordinary arguments in the full arc alphabet. -/
def ordinaryRole : R₁ Δ ↪ Arc Δ :=
  (Function.Embedding.refl _).sumMap Function.Embedding.inr

/-- The angular slots are chosen before sampling. Reusing the same
ordinary positions also preserves the perturbation in an internal test. -/
structure Slots (Δ : Type) (o n : ℕ) where
  ordinary : R₁ Δ ↪ Fin o
  active : Option Bool ↪ Fin n

namespace Slots

variable {o n : ℕ}

/-- The same allocation works for both prescriptions. -/
def ofCard [Fintype Δ] (ho : 2 * Fintype.card Δ + 4 ≤ o) (hn : 3 ≤ n) :
    Slots Δ o n where
  ordinary := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by rw [card_R₁]; exact ho))
  active := (Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb (by rw [Fintype.card_option, Fintype.card_bool]; exact hn))

/-- A single angular allowance from the fixed list of original coordinates. -/
def ofParameters {k R σ : Type} [Field k] [CommRing R] [Algebra k R] [Finite σ]
    {q : R →ₐ[k] k} {u : σ → R} (ν : InverseChart.Parameters q u)
    (ho : 2 * Nat.card σ + 4 ≤ o) (hn : 3 ≤ n) : Slots ν.J o n :=
  ofCard ((card_R₁ ν.J).ge.trans ((parameter_bounds ν).2.1.trans ho)) hn

variable (s : Slots Δ o n)

def arc : Arc Δ ↪ Fin (o + n) :=
  let split : Arc Δ ≃ R₁ Δ ⊕ Option Bool :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm
  (split.toEmbedding.trans (s.ordinary.sumMap s.active)).trans finSumFinEquiv.toEmbedding

def common : Common Δ ↪ Fin (o + n) := shared.trans s.arc

theorem arc_shared (x : Common Δ) : s.arc (shared x) = s.common x := rfl

theorem arc_extra (x : Option Δ) :
    s.arc (.inl x) = finSumFinEquiv (.inl (s.ordinary (.inl x))) := rfl

theorem common_ordinary (x : R₀ Δ) :
    s.common (.inr x) = finSumFinEquiv (.inl (s.ordinary (.inr x))) := rfl

theorem common_active (x : Option Bool) :
    s.common (.inl x) = finSumFinEquiv (.inr (s.active x)) := rfl

/-- The common perturbation uses distinct ordinary slots in either list. -/
def increment : Δ ↪ Fin o :=
  (Function.Embedding.inl.trans Function.Embedding.inr).trans s.ordinary

theorem perturb_slot (x : Δ) :
    s.common (perturb x) = finSumFinEquiv (.inl (s.increment x)) := rfl

private theorem tint_slot {L : Type} [Fintype L] (slot : L ↪ Fin (o + n))
    (wind : L → ℕ+) (shift : L → Circle)
    (x : UnitAddTorus (Fin o) × UnitAddTorus (Fin n)) (l : L) :
    (Angles.ofVars (o := o) (d := n) slot wind shift).tint (Fintype.equivFin _).symm x l =
      shift l * ((join x (slot l)).toCircle ^ (wind l : ℕ)) := by
  have h := (Angles.ofVars (o := o) (d := n) slot wind shift).tint_apply
    (Fintype.equivFin _).symm x (Fintype.equivFin L l)
  simpa only [Angles.ofVars, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.symm_apply_apply, Function.comp_apply] using h

/-- Pulling the actual winds and shifts back to the common slots gives
the same physical arguments at every angle. -/
theorem tint_shared [Fintype Δ] (wind : Arc Δ → ℕ+) (shift : Arc Δ → Circle)
    (x : UnitAddTorus (Fin o) × UnitAddTorus (Fin n)) (l : Common Δ) :
    (Angles.ofVars (o := o) (d := n) s.arc wind shift).tint
      (Fintype.equivFin _).symm x (shared l) =
    (Angles.ofVars (o := o) (d := n) s.common (wind ∘ shared) (shift ∘ shared)).tint
      (Fintype.equivFin _).symm x l := by
  rw [tint_slot, tint_slot]
  rfl

/-- The actual arguments to supply to the passive readings of the
issued wires. All are independent of the three private angles. -/
def read (wind : Arc Δ → ℕ+) (shift : Arc Δ → Circle)
    (x : UnitAddTorus (Fin o)) (l : R₁ Δ) : Circle :=
  shift (ordinaryRole l) * ((x (s.ordinary l)).toCircle ^ (wind (ordinaryRole l) : ℕ))

theorem tint_ordinary [Fintype Δ] (wind : Arc Δ → ℕ+) (shift : Arc Δ → Circle)
    (x : UnitAddTorus (Fin o)) (z : UnitAddTorus (Fin n)) (l : R₁ Δ) :
    (Angles.ofVars (o := o) (d := n) s.arc wind shift).tint
      (Fintype.equivFin _).symm (x, z) (ordinaryRole l) = s.read wind shift x l := by
  have h : s.arc (ordinaryRole l) = finSumFinEquiv (.inl (s.ordinary l)) := by
    cases l <;> rfl
  rw [tint_slot, h, join_left]
  rfl

end Slots

end
end SectionConjecture.LogBound.PriceChange.RoleSlots
