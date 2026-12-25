import SectionConjecture.LogBound.MarkedSelection.Ground
import SectionConjecture.LogBound.MarkedSelection.Conditions
import SectionConjecture.LogBound.RowAssembly.Arrival

/-!
# From local requirements to both marked tests

Proposition 12.1. In particular the finite local field precedes
the sufficiently divisible multiple and the list depths.
-/

namespace SectionConjecture.LogBound.MarkedSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}


open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts

open AV.Local Vertical.Coefficients RowAssembly

variable {σ : Type} [Finite σ] {u : σ → l.T.R}
  (T : Division.Tower l.sectionAtZero u) (hr : r.Affine)
  (G₀ : Ground f.π.F p) (F : Realization.Bands) (ε : ℝ) (d R₀ t₀ : ℕ) (δ : ℝ)

/-- Finite local requirements before the choice of the original
multiple, and finite field requirements after it. The horizontal
coordinates can use any prescribed finite list. -/
def Requirements : Prop :=
  let _ := G₀.number
  let _ := G₀.arch
  ∃ (Z X : Finset l.T.R) (η : ℝ), 0 < η ∧
    ∀ B : Disk l.T ℂ_[p], X ⊆ B.s → B.r < η →
    ∀ A : Patch T (PadicAlgCl p), Nested A B →
    ∀ᶠ J : Finset (PadicAlgCl p) in atTop, FiniteDimensional ℚ_[p] (field ℚ_[p] J) →
      ∃ N : ℕ, 0 < N ∧ ∃ H ∈ 𝓝 l.zero,
        ∀ s : l.Multiple, N ∣ s.M → s.tuple ∈ H →
        LocalData A (fun z : Z => z.val) J s →
        ∃ E₀ : IntermediateField f.π.F ℂ_[p], FiniteDimensional f.π.F E₀ ∧
          ∀ (D : s.Ring c) (E : IntermediateField f.π.F ℂ_[p]) (t : ℕ),
            FiniteDimensional f.π.F E → E₀ ≤ E → Ready r E B t D →
              Conditions hr G₀.place F ε d R₀ t₀ δ E B D t G₀.roof

/-- Choose the target disk, the nested patch, the local field,
one sufficiently divisible multiple, then a single extension and
increment for the whole unbounded sequence of lists. -/
theorem use_requirements [CharZero k] [Algebra.IsAlgebraic ℚ k] (ha : m ≤ f.π.a)
    (h : Requirements T hr G₀ F ε d R₀ t₀ δ) :
    JointInputs.Inputs l hr F ε d R₀ t₀ δ := by
  let _ := G₀.number
  let _ := G₀.arch
  obtain ⟨Z, X, η, hη, h⟩ := h
  obtain ⟨B, hX, hB⟩ := Disk.exists_for l.T (Fact.out : p.Prime)
    (Approximation.p_lt_one p) X hη
  obtain ⟨A, hA, hJ⟩ := arrival T (fun z : Z => z.val) B hr ha
  obtain ⟨J, ⟨hfin, supply⟩, hN⟩ := (hJ.and (h B hX hB A hA)).exists
  obtain ⟨N, hN, H, hH, hs⟩ := hN hfin
  obtain ⟨s, hd, hsmall, ⟨a⟩, extend⟩ := supply N hN H hH
  obtain ⟨E₀, he, use⟩ := hs s hd hsmall a
  obtain ⟨D, E, t, hE, h₀, ready⟩ := extend E₀ he
  exact use_conditions hr G₀.place F ε d R₀ t₀ δ ready (use D E t hE h₀ ready)

end
end SectionConjecture.LogBound.MarkedSelection
