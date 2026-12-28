import SectionConjecture.LogBound.PointEndpoint.EndpointSample
import SectionConjecture.LogBound.PointRoots.PairedMarking

/-!
# One marked field for the two Taylor charts

Proof-OrdinaryRun §§1 and 9.2. Retain both endpoint arrays while
adjoining the coefficients of the two lifts. The choice of field
precedes the two substitutions and the ordered lists of free axes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointEndpoint.Chart

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith Groups
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open PadicSchanuel Encoding EncodingParameters
open LocalSplitting Receiver MovingGates PointRoots TorusActions
open scoped Classical

variable {k R I T Z : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Fintype Z] {q : R →+* qbar} {η : I → Option Z} {N : ℕ}

/-- All subsequent inputs over the field use these very marked roots. -/
def SupportsInputs (l : Receiver.Lift k q η) (slot : T → R)
    (K : IntermediateField ℚ qbar) (P : T → K) (N : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] {d : Axes J} {E : IntermediateField ℚ qbar}, E ≤ K →
    ∀ u : Axes.Inputs d E Z, ∃ A : Chart T (algebraMap K qbar) u.subst N,
      (∀ t, A.f t = l.series (slot t)) ∧ A.P = P

theorem supportsInputs_of_control (l : Receiver.Lift k q η) (slot : T → R)
    (D : Receiver.Control l.map slot) {K : IntermediateField ℚ qbar}
    (hd : D.field ≤ K) (P : T → K) (hn : ∀ i, P i ≠ 0)
    (hp : ∀ t, algebraMap K qbar (P t ^ N) = q (slot t)) :
    SupportsInputs l slot K P N := by
  have mem (x : qbar) (hx : x ∈ D.field) : x ∈ Set.range (algebraMap K qbar) :=
    ⟨⟨x, hd hx⟩, rfl⟩
  intro J _ d E he u
  exact ⟨ofLift l u slot P hn hp (lift_defined l slot D mem P hp)
    (fun x hx => ⟨⟨x, he hx⟩, rfl⟩), fun _ => rfl, rfl⟩

variable {F V J Z' : Type} [Field F] [NumberField F] [Finite V] [Finite T] [Fintype Z']
    [Algebra.Etale (MvPolynomial I k) R] {q' : R →+* qbar} {η' : I → Option Z'} {D : ℕ}

/-- On the arc the ordinary entries have normalized constant term one.
Their marked roots are retained as prescribed, with only their powers
identified with one. The endpoint constants come from the two lifts. -/
theorem joint_marking (φ : F →+* qbar) (E : IntermediateField ℚ qbar)
    [FiniteDimensional ℚ E] (l : Receiver.Lift k q η) (r : Receiver.Lift k q' η')
    (slot : T → R) (unit : ∀ t, IsUnit (slot t))
    (x : V → qbar) (hx : ∀ i, x i ≠ 0) (sel : J ↪ V ⊕ T)
    {y : Bool → J → qbarˣ} (mark : ∀ s, Endpoint N (y s))
    (hb : ∀ j, (y false j).val = Sum.elim x (q ∘ slot) (sel j))
    (ha : ∀ j, (y true j).val = Sum.elim (fun _ => 1) (q' ∘ slot) (sel j))
    {ζ : qbar} (hζ : IsPrimitiveRoot ζ N) (hN : 0 < N) (hD : 0 < D)
    (G : EncodingParameters) (β θ : F) :
    ∃ K : IntermediateField ℚ qbar, FiniteDimensional ℚ K ∧ E ≤ K ∧
      ∃ (ι : F →+* K) (U : ShutterRoots.Marking N D G (ι β) (ι θ))
        (P : Bool → V ⊕ T → K),
        (algebraMap K qbar).comp ι = φ ∧ algebraMap K qbar U.ζ = ζ ∧
        (∀ s j, algebraMap K qbar (P s (sel j)) = ((mark s).r j).val) ∧
        (∀ s i, P s i ≠ 0) ∧
        (∀ i, algebraMap K qbar (P false (.inl i) ^ N) = x i) ∧
        (∀ i, P true (.inl i) ^ N = 1) ∧
        SupportsInputs l slot K (fun t => P false (.inr t)) N ∧
        SupportsInputs r slot K (fun t => P true (.inr t)) N := by
  letI := Fintype.ofFinite T
  obtain ⟨B⟩ := l.onChart.control slot
  obtain ⟨A⟩ := r.onChart.control slot
  have := B.finite
  have := A.finite
  let L := B.field ⊔ A.field
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_sup _ _
  have : FiniteDimensional ℚ ↥(E ⊔ L) := IntermediateField.finiteDimensional_sup _ _
  let X : Bool → V ⊕ T → qbar := fun s =>
    if s then Sum.elim (fun _ => 1) (q' ∘ slot) else Sum.elim x (q ∘ slot)
  have ne (s i) : X s i ≠ 0 := by
    cases s <;> rcases i with i | t
    · exact hx i
    · exact ((unit t).map q).ne_zero
    · exact one_ne_zero
    · exact ((unit t).map q').ne_zero
  have selected (s j) : (y s j).val = X s (sel j) := by
    cases s
    · exact hb j
    · exact ha j
  obtain ⟨K, fin, le, ι, U, P, hi, hu, keep, hn, hp⟩ :=
    paired_marking φ (E ⊔ L) X ne sel mark selected hζ hN hD G β θ
  have sub : L ≤ K := le_sup_right.trans le
  refine ⟨K, fin, le_sup_left.trans le, ι, U, P, hi, hu, keep, hn,
    fun i => hp false (.inl i), ?_, ?_, ?_⟩
  · intro i
    apply (algebraMap K qbar).injective
    rw [map_one]
    exact hp true (.inl i)
  · exact supportsInputs_of_control l slot B (le_sup_left.trans sub) _
      (fun t => hn false (.inr t)) (fun t => hp false (.inr t))
  · exact supportsInputs_of_control r slot A (le_sup_right.trans sub) _
      (fun t => hn true (.inr t)) (fun t => hp true (.inr t))

end SectionConjecture.LogBound.PointEndpoint.Chart
