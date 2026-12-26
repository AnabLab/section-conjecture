import SectionConjecture.LogBound.InternalSheets.PhysicalAngles
import SectionConjecture.LogBound.InternalSheets.CommonDepth

/-!
# Common perturbation after the root substitutions

Lemma 22.4, addendum Proposition 42, trmean 190–237 and 316–323.
The independent arguments in the substitution are powers of root variables.
Their induced winding includes both the root order and the power on the
physical sheet. The partition is fixed before sampling any outer variables.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.InternalSheets

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open OAI.Analysis.Harmonic PriceRows RowLaws SignedSamples TraceRows
open scoped OAI.Analysis.Harmonic

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n g : ℕ} {q : ℝ} {c : Parameters} {A : Type}

/-- The coordinates of the internal rows that realize the independent arguments of
the common point. Compare the powers and shifts after raising each root argument
to its own order. This allows different local meshes at the same physical slot. -/
structure CommonAxes (m : A → MarkedRows hk b j n q (c.ordinary + c.privateDim))
    (g : ℕ) (K : ℝ) where
  ref : A
  axis : ∀ a, Fin g ↪ (m a).L
  ordinary : ∀ i, ∃ d : Fin c.ordinary,
    (m ref).slot (axis ref i) = finSumFinEquiv (.inl d)
  slot : ∀ a i, (m a).slot (axis a i) = (m ref).slot (axis ref i)
  depth : ∀ a i, (m a).S (axis a i) = K
  power : ∀ a i, (m a).wind (axis a i) * (m a).e (axis a i) =
    (m ref).wind (axis ref i) * (m ref).e (axis ref i)
  phase : ∀ a i, (m a).shift (axis a i) ^ ((m a).e (axis a i) : ℕ) =
    (m ref).shift (axis ref i) ^ ((m ref).e (axis ref i) : ℕ)

namespace CommonAxes

variable {m : A → MarkedRows hk b j n q (c.ordinary + c.privateDim)} {K : ℝ}
    (p : CommonAxes m g K)

/-- The positions are taken from the physical row at the reference label. -/
def embedding : Fin g ↪ Fin c.ordinary :=
  (exists_ordinary_slots (m p.ref) (p.axis p.ref) p.ordinary).choose

/-- All labels use the same summand of the ordinary angle space. -/
def slots : Slots c g := Slots.ofEmbedding p.embedding

/-- The angular powers and rotations of the independent arguments, including
the powers used to pass from the roots to the original coordinates. -/
def winding : Winding g where
  powers i := (m p.ref).wind (p.axis p.ref i) * (m p.ref).e (p.axis p.ref i)
  shift i := (m p.ref).shift (p.axis p.ref i) ^ ((m p.ref).e (p.axis p.ref i) : ℕ)

/-- The selected variable of each label sits at its prescribed ordinary position. -/
theorem position (a : A) (i : Fin g) :
    (m a).slot (p.axis a i) = finSumFinEquiv (.inl (p.slots.order (.inr i))) :=
  (p.slot a i).trans
    ((exists_ordinary_slots (m p.ref) (p.axis p.ref) p.ordinary).choose_spec i)

/-- The phase equality for the actual observation, for every inner angle. -/
theorem recovered (o : p.slots.Outer b) (t : UnitAddTorus (Fin g)) (a : A) (i : Fin g) :
    (palette (m a) (p.slots.recover b (o, a, t))).2 (p.axis a i) ^
      ((m a).e (p.axis a i) : ℕ) = Circle.exp (p.winding.radians t i) := by
  rw [palette_apply, p.position a i, RowLaws.join_left, Winding.radians, exp_angle]
  change ((m a).shift (p.axis a i) *
    ((p.slots.insert (o.2.1, t) (p.slots.order (.inr i))).toCircle ^
      ((m a).wind (p.axis a i) : ℕ))) ^ _ = _
  rw [p.slots.slot, mul_pow, p.phase a i, ← pow_mul]
  have hw := congrArg (fun x : ℕ+ => (x : ℕ)) (p.power a i)
  change ((m a).wind (p.axis a i) : ℕ) * ((m a).e (p.axis a i) : ℕ) =
    (p.winding.powers i : ℕ) at hw
  rw [hw]
  rfl

/-- The actual independent arguments on the internal row, before identifying
them with the trace torus. -/
def vector (o : p.slots.Outer b) (t : UnitAddTorus (Fin g)) (a : A) : Trace.Space g :=
  fun i => tint (m a).e (m a).S (palette (m a) (p.slots.recover b (o, a, t))).2
    (p.axis a i) ^ ((m a).e (p.axis a i) : ℕ)

/-- The whole perturbation vector agrees on every row at the common depth. -/
theorem perturbation (o : p.slots.Outer b) (t : UnitAddTorus (Fin g)) (a : A) :
    p.vector o t a = Trace.angle K (p.winding.radians t) :=
  common_angle_of_row_depths (m a) p.slots p.winding o a t (p.axis a) K
    (p.depth a) (p.recovered o t a)

/-- The independent arguments of the fitted substitution evaluate to this
same vector. The fitting may use an arbitrary renaming of its roots. -/
theorem eval_independent (o : p.slots.Outer b) (t : UnitAddTorus (Fin g)) (a : A)
    {Z : Type} [Fintype Z] (φ : Z ↪ (m a).L) (axis : Fin g → Z)
    (haxis : ∀ i, φ (axis i) = p.axis a i)
    (σ : qbar →+* ℂ) (arg : Fin g → Puiseux (m a).L qbar)
    (harg : ∀ i, arg i = Puiseux.rename φ (MarkedCharts.sew Z qbar
      (MvPowerSeries.X (axis i) ^ ((m a).e (φ (axis i)) : ℕ)))) :
    (fun i => eval σ (tint (m a).e (m a).S
      (palette (m a) (p.slots.recover b (o, a, t))).2) (arg i)) = p.vector o t a := by
  rw [eval_independent_powers (m a) φ axis σ arg harg]
  funext i
  simp only [haxis, vector]

end CommonAxes

end
end SectionConjecture.LogBound.InternalSheets
