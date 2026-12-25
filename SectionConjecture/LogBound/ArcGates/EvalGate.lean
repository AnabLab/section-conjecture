import SectionConjecture.LogBound.ArcGates.Gate
import SectionConjecture.LogBound.ArcGates.PartialEval
import SectionConjecture.LogBound.ArcGates.Naturality

/-!
# Evaluating the arc gates

Bridge item (3) for the arc gates (`#542`, R5). The arc gate is the centre gate of the
`y`-expansions of the frames at two centres (`arcGate`). At a point `z` where the
`y`-slices of the frames converge absolutely, and where the centres and their inverses
converge absolutely, the gate converges absolutely. Its value is the centre gate of the
frames evaluated in the variables of `L` with `y` kept formal (`yEval`), between the
evaluated centres.

The proof follows openai/math's `CompositeHeights.eval_step` pattern: build the gate over the
convergent series `absoluteRing σ z`, then change rings (`centreGate_map`) by the inclusion and
by `evalRingHom`.

* `yExpandAt`: the `y`-expansion of a series of `yAbsRing σ z`, with coefficients in
  `absoluteRing σ z`.
* `unitAt`, `evalUnit`: a unit whose inverse also converges, and its value.
* `absoluteM_centreGate`, `evalM_centreGate`: the generic statement for `centreGate`.
* `absoluteM_arcGate`, `evalM_arcGate`: the arc gate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ArcGates

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux
open ScalarGates
open Equiv (Perm)

variable {L K : Type} [Fintype L] [Field K] {W : Type} [NormedField W]
  (σ : K →+* W) (z : L → W)

/-! ### Expansions and units over the convergent series -/

/-- The `y`-expansion of a series of `yAbsRing σ z`, as a power series over the series that
converge absolutely at `z`. -/
def yExpandAt (F : yAbsRing σ z) : PowerSeries (absoluteRing σ z) :=
  PowerSeries.mk fun k => ⟨ySlice (k : ℤ) F.val, F.2.2 k⟩

theorem map_subtype_yExpandAt (F : yAbsRing σ z) :
    PowerSeries.map (absoluteRing σ z).subtype (yExpandAt σ z F) = yExpand F.val := by
  ext k
  rw [PowerSeries.coeff_map, yExpandAt, PowerSeries.coeff_mk, coeff_yExpand]
  rfl

theorem map_evalRingHom_yExpandAt [CompleteSpace W] (F : yAbsRing σ z) :
    PowerSeries.map (evalRingHom σ z) (yExpandAt σ z F) = yEval σ z F := by
  ext k
  rw [PowerSeries.coeff_map, yExpandAt, PowerSeries.coeff_mk, coeff_yEval]
  rfl

/-- A unit converging absolutely at `z` whose inverse also converges, as a unit of the
convergent series. -/
def unitAt (α : (Puiseux L K)ˣ) (hα : Absolute σ z (α : Puiseux L K))
    (hα' : Absolute σ z ((α⁻¹ : (Puiseux L K)ˣ) : Puiseux L K)) : (absoluteRing σ z)ˣ where
  val := ⟨α, hα⟩
  inv := ⟨(α⁻¹ : (Puiseux L K)ˣ), hα'⟩
  val_inv := Subtype.ext α.mul_inv
  inv_val := Subtype.ext α.inv_mul

theorem map_subtype_unitAt (α : (Puiseux L K)ˣ) (hα : Absolute σ z (α : Puiseux L K))
    (hα' : Absolute σ z ((α⁻¹ : (Puiseux L K)ˣ) : Puiseux L K)) :
    Units.map (absoluteRing σ z).subtype.toMonoidHom (unitAt σ z α hα hα') = α :=
  Units.ext rfl

/-- The value at `z` of a unit whose inverse also converges. -/
def evalUnit [CompleteSpace W] (α : (Puiseux L K)ˣ) (hα : Absolute σ z (α : Puiseux L K))
    (hα' : Absolute σ z ((α⁻¹ : (Puiseux L K)ˣ) : Puiseux L K)) : Wˣ :=
  Units.map (evalRingHom σ z).toMonoidHom (unitAt σ z α hα hα')

@[simp] theorem evalUnit_val [CompleteSpace W] (α : (Puiseux L K)ˣ)
    (hα : Absolute σ z (α : Puiseux L K))
    (hα' : Absolute σ z ((α⁻¹ : (Puiseux L K)ˣ) : Puiseux L K)) :
    (evalUnit σ z α hα hα' : W) = eval σ z (α : Puiseux L K) :=
  rfl

/-! ### The centre gate -/

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] (D : ℕ)
  {F G : Matrix Λ Λ (Puiseux (Option L) K)} (hF : ∀ x y, F x y ∈ yAbsRing σ z)
  (hG : ∀ x y, G x y ∈ yAbsRing σ z) {α β : (Puiseux L K)ˣ}
  (hα : Absolute σ z (α : Puiseux L K))
  (hα' : Absolute σ z ((α⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
  (hβ : Absolute σ z (β : Puiseux L K))
  (hβ' : Absolute σ z ((β⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))

/-- A matrix with entries in `yAbsRing σ z`, evaluated in the variables of `L` with `y`
kept formal. -/
def yEvalM [CompleteSpace W] (F : Matrix Λ Λ (Puiseux (Option L) K))
    (hF : ∀ x y, F x y ∈ yAbsRing σ z) : Matrix Λ Λ (PowerSeries W) :=
  Matrix.of fun x y => yEval σ z ⟨F x y, hF x y⟩

/-- The centre gate built over the series converging absolutely at `z`. -/
def centreGateAt : Matrix (Λ × Fin D) (Λ × Fin D) (absoluteRing σ z) :=
  centreGate D (Matrix.of fun x y => yExpandAt σ z ⟨F x y, hF x y⟩)
    (Matrix.of fun x y => yExpandAt σ z ⟨G x y, hG x y⟩)
    (unitAt σ z α hα hα') (unitAt σ z β hβ hβ')

theorem centreGateAt_map :
    (centreGateAt σ z D hF hG hα hα' hβ hβ').map (absoluteRing σ z).subtype =
      centreGate D (F.map yExpand) (G.map yExpand) α β := by
  rw [centreGateAt, centreGate_map, map_subtype_unitAt, map_subtype_unitAt]
  congr 1

include hF hG hα hα' hβ hβ' in
/-- The centre gate of frames whose `y`-slices converge absolutely, between centres
converging absolutely with their inverses, converges absolutely. -/
theorem absoluteM_centreGate :
    AbsoluteM σ z (centreGate D (F.map yExpand) (G.map yExpand) α β) := by
  rw [← centreGateAt_map σ z D hF hG hα hα' hβ hβ']
  exact fun x y => (centreGateAt σ z D hF hG hα hα' hβ hβ' x y).2

/-- **The value of a centre gate** is the centre gate of the frames evaluated with `y` kept
formal, between the evaluated centres. -/
theorem evalM_centreGate [CompleteSpace W] :
    evalM σ z (centreGate D (F.map yExpand) (G.map yExpand) α β) =
      centreGate D (yEvalM σ z F hF) (yEvalM σ z G hG) (evalUnit σ z α hα hα')
        (evalUnit σ z β hβ hβ') := by
  rw [← centreGateAt_map σ z D hF hG hα hα' hβ hβ', evalM, Matrix.map_map]
  change (centreGateAt σ z D hF hG hα hα' hβ hβ').map (evalRingHom σ z) = _
  rw [centreGateAt, centreGate_map]
  congr 1

/-! ### The arc gate -/

variable [CharZero K] {N : ℕ} [NeZero N] {A : Type} [Fintype A] [DecidableEq A]
  {ζ : K} {P : (A × ZMod N → ZMod N) → Perm Λ} {T : (Unit → ZMod N) → Perm Λ}
  {mon : A → Puiseux L K} {deg : A → ℕ} {p q : ArcCentre L K}
  (hq : ∀ x y, arcFrame ζ P T q.root mon deg x y ∈ yAbsRing σ z)
  (hp : ∀ x y, arcFrameInv ζ P T p.root mon deg x y ∈ yAbsRing σ z)
  (hpN : Absolute σ z ((p.root ^ N : (Puiseux L K)ˣ) : Puiseux L K))
  (hpN' : Absolute σ z (((p.root ^ N)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))
  (hqN : Absolute σ z ((q.root ^ N : (Puiseux L K)ˣ) : Puiseux L K))
  (hqN' : Absolute σ z (((q.root ^ N)⁻¹ : (Puiseux L K)ˣ) : Puiseux L K))

include hq hp hpN hpN' hqN hqN'

/-- The arc gate converges absolutely where its frames and centres do. -/
theorem absoluteM_arcGate : AbsoluteM σ z (arcGate D ζ P T mon deg p q) :=
  absoluteM_centreGate σ z D hq hp hpN hpN' hqN hqN'

/-- **The value of the arc gate** is the centre gate of the frames evaluated with `y` kept
formal, between the evaluated centres `c_p^N` and `c_q^N`. -/
theorem evalM_arcGate [CompleteSpace W] :
    evalM σ z (arcGate D ζ P T mon deg p q) =
      centreGate D (yEvalM σ z _ hq) (yEvalM σ z _ hp) (evalUnit σ z _ hpN hpN')
        (evalUnit σ z _ hqN hqN') :=
  evalM_centreGate σ z D hq hp hpN hpN' hqN hqN'

end

end SectionConjecture.LogBound.ArcGates
