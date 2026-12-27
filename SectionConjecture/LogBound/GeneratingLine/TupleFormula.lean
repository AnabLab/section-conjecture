import SectionConjecture.LogBound.GeneratingLine.OrderedTuple
import SectionConjecture.LogBound.GeneratingLine.ManyAxes

/-!
# One formula and one horizontal lift for the marked tuple

Trmark 155–209. Fix the loop conditions and a compact family of
horizontal coordinates on the cusp faces. The formula is chosen
before the vertex family and either finite list of additional functions for descent.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open MarkedCharts Polynomial RootedSweep
open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ}
    {F : IntermediateField ℚ ℂ} (O : VariationTuple)
    (σ : k →+* ℂ) (hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x)

variable {c v : TupleIndex O → F} (b : TupleIndex O → R)
    [FiniteDimensional ℚ F] [Algebra.IsAlgebraic ℚ k] [IsDomain R]

private theorem axes {α : Type} (d : TupleIndex O → α) (P : α → Prop) :
    (∀ i : TupleIndex O, i.2.isNone = true → P (d i)) ↔ ∀ j, P (d ⟨j, none⟩) := by
  refine ⟨fun h j => h _ rfl, ?_⟩
  rintro h ⟨j, a⟩ hi
  cases a
  · exact h j
  · cases hi

set_option maxHeartbeats 400000 in
/-- Order the punctures on the pulled-back tuple, before the final descent. -/
theorem tuple_formula_early (h : ∀ j, (O.t j).E ≤ F)
    (dense : DenseRange (algebraMap F ℂ))
    (hf : f.Etale) (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (zero : ∀ j, b ⟨j, none⟩ = 0) (hv : ∀ j, v ⟨j, none⟩ = 1)
    (face : MvPolynomial.aeval (z ∘ q ∘ b) (tupleProduct O h) ≠ 0)
    (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    (K : Set (TupleIndex O → ℂ)) (hK : IsCompact K)
    (h₀ : ∀ y ∈ K, ∀ j, y ⟨j, none⟩ = 0) {Λ : Type} [Finite Λ]
    (γ : Λ → Path (algebraMap F ℂ ∘ c) (algebraMap F ℂ ∘ c)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Formula c v, Shadows P K γ δ ∧
      ∃ e : TupleOrigin f p q z, ∀ (L : e.Lift) {J : Type} [Finite J] (w : J → E)
        (s : Set E), s.Finite → ∀ (t : Set R), t.Finite → ∀ (extra : Set L.B), extra.Finite →
          Nonempty (TupleAt O σ hz w b s t P e L extra) := by
  obtain ⟨a, F', hF', ha, mem⟩ := exists_ground_lift σ F
  have hx (j : O.J) : (z ∘ q ∘ b) ⟨j, none⟩ = 0 := by simp [zero]
  let m := parameters p f a b
  have hm := parameters_zero σ hz a ha hq b
  have hface : (z.comp q) (m (tupleProduct O h)) ≠ 0 :=
    (RingHom.congr_fun hm _).trans_ne face
  obtain ⟨U, _, _, i, π, hi, hπ, unit⟩ := keep_open (z.comp q) _ hface
  have hmi : π.comp (i.comp m) = (MvPolynomial.aeval (z ∘ q ∘ b)).toRingHom := by
    rw [← RingHom.comp_assoc, hπ]
    exact hm
  have aux : tupleOpen O h (algebraMap F ℂ ∘ c) := by
    rw [hc, tupleProduct_open]
    intro j
    exact (O.B j).open.good_coord ((O.U j).loc (O.cp j))
  obtain ⟨P, _, o, shadow, eq⟩ :=
    TwoAxes.ordered_many (fun i : TupleIndex O => i.2.isNone) dense c v
      ((axes O v (· = 1)).mpr hv) K hK (fun y hy => (axes O y (· = 0)).mpr (h₀ y hy))
      (z ∘ q ∘ b) ((axes O (z ∘ q ∘ b) (· = 0)).mpr hx) (tupleProduct O h) face
      ⟨(axes O (algebraMap F ℂ ∘ c) (· ≠ 0)).mpr aux.1, aux.2⟩ γ δ hδ (i.comp m) π hmi
  refine ⟨P, shadow, ordered_tuple_early O σ hz b h hf hp hq zero
    a F' ha mem i π hi hπ unit o P ?_⟩
  intro t x htx h₁ w
  rw [eq t x htx ((axes O x (· = 0)).mpr h₁), axes O (P.atPoint x w) (· ≠ 0)]
  rfl

set_option maxHeartbeats 400000 in
/-- Specialize the common formula to the initial lift. -/
theorem tuple_formula (h : ∀ j, (O.t j).E ≤ F)
    (dense : DenseRange (algebraMap F ℂ))
    (hf : f.Etale) (hp : p.Etale) (hq : q.comp p = evalRingHom 0)
    (zero : ∀ j, b ⟨j, none⟩ = 0) (hv : ∀ j, v ⟨j, none⟩ = 1)
    (face : MvPolynomial.aeval (z ∘ q ∘ b) (tupleProduct O h) ≠ 0)
    (hc : algebraMap F ℂ ∘ c = tupleCenter O)
    (K : Set (TupleIndex O → ℂ)) (hK : IsCompact K)
    (h₀ : ∀ y ∈ K, ∀ j, y ⟨j, none⟩ = 0) {Λ : Type} [Finite Λ]
    (γ : Λ → Path (algebraMap F ℂ ∘ c) (algebraMap F ℂ ∘ c)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Formula c v, Shadows P K γ δ ∧
      ∀ {J : Type} [Finite J] (w : J → E) (s : Set E), s.Finite → ∀ (t : Set R), t.Finite →
        Nonempty (OrderedTuple (p := p) (q := q) O σ hz w b s t P) := by
  obtain ⟨P, shadow, e, choose⟩ :=
    tuple_formula_early O σ hz b h dense hf hp hq zero hv face hc K hK h₀ γ δ hδ
  refine ⟨P, shadow, ?_⟩
  intro J _ w s hs t ht
  obtain ⟨r⟩ := choose e.base w s hs t ht ∅ Set.finite_empty
  exact ⟨r.tuple⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
