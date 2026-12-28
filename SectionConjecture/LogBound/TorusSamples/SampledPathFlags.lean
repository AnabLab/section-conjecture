import SectionConjecture.LogBound.TorusExpansion.BranchSamples
import SectionConjecture.LogBound.PeriodFlags.MarkedHodgeFlag
import SectionConjecture.LogBound.PeriodFlags.TranslatedMarking
import SectionConjecture.LogBound.TorusSamples.SampledReference

/-!
# Markings over the same sampled point

The periods, complementary generators and path representatives may
vary within a fibre. The actual sample is common to it. Consequently
the first-half vanishing test, and hence the omitted index, is common
as well. No vanishing at a nonzero sample time is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusSamples.Reserved

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open JointPlan.Centres JointPlan.Centres.PeriodMarking PeriodFlags
open MvPolynomial Matrix Filter FlagInterpolation

variable {h d R : ℕ} {e : Even h} {T : Type} {slots : (Fin h ⊕ Fin h) ↪ T}

theorem atOrigin_iff (a : PeriodMarking e) (Ω : Matrix (Fin h) (Fin h) ℂ)
    (ℓ : Fin h → ℂ)
    (letters : ∀ i : Fin h, i.val < h / 2 →
      a.coord (X i) = ShortTranslations.affine Ωᵀ (-ℓ) i) :
    atOrigin a ↔ ∀ j : Fin h, j.val < h / 2 → ℓ j = 0 := by
  unfold atOrigin
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [letters j hj, signed_affine]
  simp

variable {H : Hall} {A : Panel 2 H (Unit ⊕ Fin h)} {V : Panel 2 H (Request h d)}

set_option maxHeartbeats 400000 in
/-- Read both fibres in a path chart. The constant term needed for
the arc quotient only sees the Lie slots of the chosen sample. -/
theorem Paths.sampled_flags (p : Paths h) (e : Even h) (b : Sample slots)
    (pow : PolynomialPower A d V) (v : Bool → H.Mark)
    (base : ∀ u k, A.drape (v u) k = std (holomorphicGrade h) k)
    (Ω M : Bool → Matrix (Fin h) (Fin h) ℂ) (ℓ : Bool → Fin h → ℂ)
    (block : ∀ u, (A.P (v u)).val =
      Matrix.fromBlocks 1 (Matrix.of fun _ j => ℓ u j) 0 (Ω u))
    (inv : ∀ u, (Ω u)ᵀ * M u = 1)
    (col : ∀ u i j, Ω u i (holomorphic e j) = p.basis u (Pi.single i 1) j)
    (row : ∀ j, ℓ false (holomorphic e j) = p.log false j)
    (sample : ∀ j, ℓ true j = b.point (slots (.inr j)) - 1) :
    let m := shiftArc (p.marking e) (M true *ᵥ ℓ true)
    (∀ u, (V.fiber (v u)).F = ((m u).coefficients d).mhs.F) ∧
      (atOrigin (m true) ↔ ∀ j : Fin h, j.val < h / 2 → b.point (slots (.inr j)) = 1) := by
  intro m
  have letters := p.sampled_generator e Ω ℓ (M true) (inv true) col row
  refine ⟨fun u => pow.marked_hodge_flag (v u) (m u) (base u)
    (Ω u) (M u) (ℓ u) (block u) (inv u) (letters u), ?_⟩
  rw [atOrigin_iff (m true) (Ω true) (ℓ true) (letters true)]
  simp only [sample, sub_eq_zero]

variable {S : MarkedWires.Shape} {Γ : ℕ → Type} {ok : ℕ → Prop} {V₀ : ℕ → Place}
    {B : Scales.Band} {u : ℕ → ℝ}
    (d : ℕ) (L : Ultrafilter ℕ) (hok : ∀ᶠ i in L.toFilter, ok i)
    (row : ∀ i, ok i → Row S h R (V₀ i)) (m : ℕ)
    (hm : ∀ i hi, Nat.card (row i hi).chart.pointVariables.α = m)
    (hΓ : ∀ i, ok i → Nonempty (Γ i)) (path : ∀ i, ok i → Γ i → Paths h)
    (arc : ∀ i, ok i → Γ i → PeriodMarking e)

attribute [local instance] Place.field

include hok hm hΓ in
/-- Select the reference with the actual omitted index using a single
sample at each good stage, even if the markings vary over all lifts. -/
theorem Row.reference_of_sample (hR : 0 < R) (b : ∀ i, ok i → Sample slots)
    (test : ∀ᶠ i in L.toFilter, ∀ hi x,
      atOrigin (arc i hi x) ↔ ∀ j : Fin h, j.val < h / 2 → (b i hi).point (slots (.inr j)) = 1)
    (ordinary : ∀ᶠ i in L.toFilter, ∀ hi, (row i hi).chart.ReadOrdinary B (u i)) :
    let g := fun i hi x => (row i hi).sampled (path i hi x) (arc i hi x)
    ∃ i hi x, let ref := g i hi x
      (ref.omitted d = 0 ∨ ref.omitted d = d) ∧
      ∀ᶠ j in L.toFilter, ∀ hj y,
        let z := g j hj y
        ∃ (r : ref.chart.SameRanks z.chart) (h : z.omitted d = ref.omitted d),
          let D := ref.data z d 0 0 0 0 0 r h hR
          D.jets.atPlace (V₀ j) ∧
          OrdinaryAt B (u j) R D.jets.ordinary D.jets.ordinaryEquationColumn D.jets.embedding := by
  refine Row.sampled_reference d L hok row m hm hΓ path arc hR ?_ ordinary
  filter_upwards [test] with i hi good x y
  exact (hi good x).trans (hi good y).symm

end SectionConjecture.LogBound.TorusSamples.Reserved
