import SectionConjecture.LogBound.PointEndpoint.Prices
import SectionConjecture.LogBound.LocalSplitting.ReceiverBounds
import SectionConjecture.LogBound.TraceCharts.PathIncrements
import SectionConjecture.LogBound.PointArc.Samples
import SectionConjecture.LogBound.ShutterRoots.Endpoint
import SectionConjecture.LogBound.TorusSamples.Reserved

/-!
# The marked scalar endpoint on the same displacement chart

The series before substitution are the ordinary Taylor lift of the regular
functions on the endpoint chart. The evaluation used for the physical roots
is therefore the continuation on that chart, including its displacement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointEndpoint.Chart

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Groups
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open PadicSchanuel Encoding EncodingParameters
open LocalSplitting Receiver MovingGates Specialize PointRoots
open scoped Classical

variable {k R I Z J K T : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Fintype Z] [Fintype J] [Field K] {q : R →+* qbar} {η : I → Option Z}
    {d : Axes J} {E : IntermediateField ℚ qbar}
    (l : Receiver.Lift k q η) (u : Axes.Inputs d E Z)
    {φ : K →+* qbar} {N : ℕ} (slot : T → R)

/-- The control on the lift includes each selected coordinate, after
subtracting its constant coefficient. -/
private theorem lift_coeff (D : Receiver.Control l.map slot)
    (t : T) (a : Z → ℤ) (ha : a ≠ 0) :
    ∃ i, (sew Z qbar (D.w i)).coeff a = (l.series (slot t)).coeff a := by
  obtain ⟨i, hi⟩ := D.includes t
  refine ⟨i, ?_⟩
  rw [hi, map_sub, sew_C]
  simp [Receiver.Lift.series, HahnSeries.coeff_sub, ha]

/-- No larger coefficient field is needed after adjoining the marked
powers, the finite control field and the coefficients of the inputs. -/
theorem lift_defined (D : Receiver.Control l.map slot) (he : ∀ x ∈ D.field, x ∈ Set.range φ)
    (P : T → K) (hp : ∀ t, φ (P t ^ N) = q (slot t)) (t : T) (a : Z → ℤ) :
    (l.series (slot t)).coeff a ∈ Set.range φ := by
  by_cases ha : a = 0
  · rw [ha, l.constant]
    exact ⟨_, hp t⟩
  obtain ⟨i, hi⟩ := lift_coeff l slot D t a ha
  rw [← hi]
  exact he _ (D.in_field i a)

/-- Choose the same marked roots as on the moving cover. -/
def ofLift (P : T → K) (hn : ∀ t, P t ≠ 0) (hp : ∀ t, φ (P t ^ N) = q (slot t))
    (hf : ∀ t a, (l.series (slot t)).coeff a ∈ Set.range φ)
    (he : ∀ x ∈ E, x ∈ Set.range φ) : Chart T φ u.subst N where
  f t := l.series (slot t)
  nonneg t := l.nonneg (slot t)
  moved := rfl
  defined := hf
  inputs j _ a := he _ ((mem_coeffIn.mp (u.valid j).field) a)
  P := P
  nonzero := hn
  root t := (hp t).trans (l.constant (slot t)).symm

variable {e : J → ℕ+} {g : J → ℝ} {A : Chart T φ u.subst N}
    (hf : ∀ t, A.f t = l.series (slot t)) (τ : qbar →+* ℂ)

include hf in
/-- Apply the original displacement price at every coordinate. -/
theorem lift_prices (D : Receiver.Control l.map slot) (v : Emb qbar)
    (hu : ∀ t j, Bill e v.base v.cHom g 0
      (-(displacementSlope Z v (D.slope v) (discount v N (q (slot t))))) (u.val j)) :
    A.Prices v e g := by
  refine ⟨fun t => ⟨D.slope v, D.slope.nonneg v, ?_, ?_⟩⟩
  · intro a _ ha
    obtain ⟨i, hi⟩ := lift_coeff l slot D t a ha
    rw [hf, ← hi]
    exact D.estimate v i a
  · rw [hf, l.constant]
    exact hu t

include hf in
/-- The unperturbed power, to be tested against the ordinary minors. -/
theorem lift_power (t : T) : φ (A.P t ^ N) = q (slot t) := by
  rw [A.root, hf, l.constant]

include hf in
/-- The power after evaluating the point roots on this sheet. -/
theorem lift_value (price : A.Prices (Emb.ofCompleted none τ) e g)
    {z : J → ℂ} (hz : ∀ j, ‖z j‖ < rad e g j) (t : T) :
    (sample price hz).value t = eval τ z (l.read u (slot t)) := by
  have eq := value (z := z) price hz t
  unfold Chart.read at eq
  rw [hf] at eq
  refine eq.trans ?_
  rw [Emb.cHom_ofCompleted] <;> rfl

include hf in
/-- The continued chart point provides the actual endpoint. Only the
ground and independent coordinates are prescribed along the path. -/
theorem continued_value [Algebra.Etale (MvPolynomial I k) R]
    {Y : Type} [TopologicalSpace Y] {D : Set Y} (hD : IsPreconnected D)
    (z : Y → J → ℂ) (hz : ContinuousOn z D)
    (ha : ∀ y ∈ D, ∀ x, Absolute τ (z y) (l.read u x))
    (hc : ∀ y ∈ D, ∀ x, ∃ c : J → ℂ, Absolute τ c (l.read u x) ∧ ∀ j, ‖z y j‖ < ‖c j‖)
    (χ : Y → R →+* ℂ) (hχ : ∀ x, ContinuousOn (fun y => χ y x) D)
    (hg : ∀ y ∈ D, ∀ a, χ y (algebraMap (MvPolynomial I k) R (MvPolynomial.C a)) =
      τ (ground I q a))
    (hu : ∀ y ∈ D, ∀ i, χ y (coord k R i) =
      τ (q (coord k R i)) + (η i).elim 0 (fun j => eval τ (z y) (u.val j)))
    {y₀ : Y} (hy₀ : y₀ ∈ D) (hz₀ : ∀ j ∈ d.free, z y₀ j = 0)
    (h₀ : χ y₀ = τ.comp q) (price : A.Prices (Emb.ofCompleted none τ) e g)
    {y : Y} (hy : y ∈ D) (strict : ∀ j, ‖z y j‖ < rad e g j) (t : T) :
    (sample price strict).value t = χ y (slot t) :=
  (lift_value l u slot hf τ price strict t).trans
    (TraceCharts.eval_read_along l u τ hD z hz ha hc χ hχ hg hu hy₀ hz₀ h₀ y hy (slot t))

end SectionConjecture.LogBound.PointEndpoint.Chart

namespace SectionConjecture.LogBound.PointRoots.Sample

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Groups
open PadicSchanuel Encoding EncodingParameters TorusSamples

variable {O T J K : Type} [Fintype J] [Finite O] [Finite T] [Field K] [CharZero K]
    {N : ℕ} [NeZero N] {σ : K →+* completedAt none} {e : J → ℕ+} {g : J → ℝ}
    {z : J → completedAt none}

/-- In the reserved physical list the right summand contains exactly
the evaluated endpoint, regardless of the choice of ordinary left sample. -/
theorem joined_value (B : Sample O N σ z e g) (A : Sample T N σ z e g)
    {D : ℕ} {G : EncodingParameters} {β θ : K}
    (U : ShutterRoots.Marking N D G β θ) (hβ : β ≠ 0) (u t : ℂˣ) (j : T) :
    (U.values (V := Reserved.points O T) hβ σ
      ((PointArc.join B A).roots (RingHom.id ℂ)) u t (.inl (.inl (.inr j)))).val = A.value j :=
  (PointArc.join B A).power (RingHom.id ℂ) (.inr j)

end SectionConjecture.LogBound.PointRoots.Sample
