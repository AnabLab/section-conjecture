import SectionConjecture.LogBound.LocalSplitting.ReceiverMarks
import SectionConjecture.LogBound.TorusExpansion.CompareTape

/-!
# Auxiliary convergence on the corrected tape

Trperiod 982–1013. Fix the auxiliary tuple on the corrected tape
before choosing a lift of the origin or a marking.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux
open MovingGates MarkedCharts Specialize LocalSplitting
open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback
open Real (log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

variable {P : Projector G p} {l : o.Charts P}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c : ℕ}
  (Y : Interpolation A c d)

local notation "vars" => ν.J ⊕ ν.J

/-- One auxiliary tuple works for the entire paired fibre,
even when each lift has its own controls and ink. -/
theorem common_marks
    (n : ℕ) (v : l.T.R →ₐ[k] k) (χ : k →+* qbar) (ξ : qbar →+* PadicAlgCl p)
    {S : Bottom} (W : Coords S) {J L : Type} [Fintype J] [Fintype L] {b : Axes L}
    {E₀ : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E₀)
    (eJ : J → ℕ+) (e : L → ℕ+) (t : J) (err : ν.J ↪ J)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b.free) (z' : J → ℂ_[p])
    {R₀ h ε : ℝ} {T' : Type} [CommRing T'] [Algebra (MvPolynomial (vars) k) T']
    (π : S.A →+* T') (r : ℝ) :
    let ω := (localPlace ξ).cHom
    let slot : ν.J → Slots σ ρ P.a ⊕ τ := fun j => .inl (.inl (ν.index j))
    let f := Axes.arc Q.rule (RationalRows.weight Complexity.lie) c A.expansion.chart
      (Y.targets n) E₀ eJ e t err ⌊h ^ 2⌋₊ slot Δ hE hd
    Corrected ⟨p, Fact.out⟩ c ⌊h ^ 2⌋₊ R₀ h ε (ω.comp Q.ground.φ) (Y.arc n ∘ slot)
      t err eJ (algebraMap k ℂ_[p] Q.rule.t.val) (fun i => ω (χ (v (u (ν.index i))))) z' →
    ∃ a : L → ℂ_[p], (∀ i, a i ≠ 0) ∧
      (∀ i, Absolute ω (Sum.elim z' a) (f.val i)) ∧
      ∀ {qa : T' →+* qbar} (f₀ : Lift k qa (some : vars → Option vars))
        (C : Control f₀.map (π ∘ W.u)) (C' : Control (marked W (qa.comp π)) W.u)
        {w : Ink W.Var},
        chartDepth W.Var (C'.slope (localPlace ξ)) 0 ≤ r →
        chartDepth vars (C.slope (localPlace ξ)) r ≤ R₀ →
        w.s (localPlace ξ) < r →
      let g := f.plug (f₀.increments W π)
      (∀ x, Absolute ω (Sum.elim z' a) (f₀.read f x)) ∧
      (∀ x, Absolute ω (Sum.elim z' a) (g.run (W.baseSeries (qa.comp π) x))) ∧
      ∀ {Y : Type} {M : MarkedChart S} {R : Route S Y} {γ : R.Markings M W},
        Lit w R γ → ∀ i y, RunConv g ω (Sum.elim z' a) ((γ i).1 y) ∧
          Absolute ω (Sum.elim z' a) (g.run ((γ i).1 y)) := by
  intro ω slot f hcor
  exact Corrected.common_marks (o := localPlace ξ) (W := W) (k := k) (r := r) π Q.rule
    (RationalRows.weight Complexity.lie) c A.expansion.chart (Y.targets n)
    hE eJ e t err ⌊h ^ 2⌋₊ slot Δ hd _ (fun i => ω (χ (v (u (ν.index i)))))
    A.growth_nonneg rfl hcor

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
