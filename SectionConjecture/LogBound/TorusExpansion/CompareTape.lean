import SectionConjecture.LogBound.LocalSplitting.ComparePair
import SectionConjecture.LogBound.LocalSplitting.RightData
import SectionConjecture.LogBound.TorusExpansion.Origin

/-!
# Comparing the marked tape on the open pair chart

Trperiod 982–1013. The tape uses the selected parameters on the
left and independent coordinates on the right. Apply the correction
before choosing the lift of the origin. Each lift then gives a point over the prescribed
ordinary arguments and the comparison for both rings.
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

attribute [local instance] PairPatch.ring PairPatch.alg
attribute [local instance] PairPatch.RightData.ring PairPatch.RightData.alg

variable {den : l.T.R} (B : PairPatch l.T den (u ∘ ν.index) ν.coord)
    (E : Type) [CommRing E] [Algebra (Localization.Away den) E]
    [Algebra.Etale (Localization.Away den) E]

local notation "ringC" => Cover B.plus.toRingHom E
local notation "inc" => algebraMap B.A ringC
local notation "vars" => ν.J ⊕ ν.J

/-- Compare a single corrected tape on an independent right chart.
The conclusion still specifies the right point on the original chart. -/
theorem compare_tape_at (D : PairPatch.RightData B)
    (hc : A.Centered) (n : ℕ) (v : l.T.R →ₐ[k] k)
    (g : qbar ≃ₐ[ℚ] qbar) (φ : k →+* qbar) (hg : ∀ x : Q.ground.F, g (Q.ground.φ x) = φ x.val)
    (ξ : qbar →+* PadicAlgCl p) {R₀ h ε η : ℝ}
    {S : Bottom} (W : Coords S) (π : S.A →+* ringC) (hπ : π (W.u 0) = 0)
    {J L : Type} [Fintype J] [Fintype L] {b : Axes L}
    {E₀ : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E₀)
    (eJ : J → ℕ+) (e : L → ℕ+) (t : J) (err : ν.J ↪ J) (ht : t ∉ Set.range err)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b.free) (E₁ : IntermediateField ℚ qbar)
    (z₀ : J → ℂ_[p]) :
    let χ := g.symm.toRingEquiv.toRingHom.comp φ
    let ω := (localPlace ξ).cHom
    Y.Corrects n R₀ h ε ω (fun i => χ (v (u (ν.index i)))) →
    (∀ x : l.T.R →+* qbar, x.comp (algebraMap k l.T.R) = χ →
      (∀ i, ‖ω (x (u i)) - ω (χ (l.T.origin (u i)))‖ ≤ η) →
      (∀ i, x (u (ν.index i)) = χ (v (u (ν.index i)))) → x = χ.comp v.toRingHom) →
    letI := coordinates (k := k) B.plus.toRingHom E D.args
    let slot : ν.J → Slots σ ρ P.a ⊕ τ := fun j => .inl (.inl (ν.index j))
    let f := Axes.arc Q.rule (RationalRows.weight Complexity.lie) c A.expansion.chart
      (Y.targets n) E₀ eJ e t err ⌊h ^ 2⌋₊ slot Δ hE hd
    let b₁ := Axes.common E₁ e Δ hd
    ∃ z' : J → ℂ_[p], (∀ j, j ≠ t → j ∉ Set.range err → z' j = z₀ j) ∧
      Corrected ⟨p, Fact.out⟩ c ⌊h ^ 2⌋₊ R₀ h ε (ω.comp Q.ground.φ) (Y.arc n ∘ slot)
        t err eJ (algebraMap k ℂ_[p] Q.rule.t.val) (fun i => ω (χ (v (u (ν.index i))))) z' ∧
      ∀ a : Sol B.atOrigin.toRingHom ringC,
        let qa := origin B.plus.toRingHom B.atOrigin χ a
        ∀ (f₀ : Lift k qa (some : vars → Option vars))
          (C : Control f₀.map (π ∘ W.u)) (C' : Control (marked W (qa.comp π)) W.u)
          (r : ℝ), 0 ≤ r → chartDepth W.Var (C'.slope (localPlace ξ)) 0 ≤ r →
          chartDepth vars (C.slope (localPlace ξ)) r ≤ R₀ →
          Locates f₀ (fun i => inc (B.left (u i))) η R₀ →
          ∃ (qb : ringC →+* qbar) (f₁ : Lift k qb (freeze : vars → Option ν.J)),
            qb.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom ∧
            qb.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom ∧
            (∀ x, spec ω z' (f₀.read f x) = up ω (f₁.read b₁ x)) ∧
            (∀ x, spec ω z' ((f.plug (f₀.increments W π)).run (W.baseSeries (qa.comp π) x)) =
              up ω ((b₁.plug (f₁.increments W π)).run (W.baseSeries (qb.comp π) x))) := by
  intro χ ω hc₀ hsep slot f b₁
  let := coordinates (k := k) B.plus.toRingHom E D.args
  obtain ⟨z', hz', hcor⟩ := hc₀ t err eJ z₀ ht
  refine ⟨z', hz', hcor, ?_⟩
  intro a qa f₀ C C' r hr hC' hC loc
  have ha := hc.pullback φ g hg B.plus.toRingHom D.args B.atOrigin a
    (fun j => DFunLike.congr_fun B.pointL _)
    (fun j => (DFunLike.congr_fun D.point _).trans (D.zero j))
  obtain ⟨qb, f₁, hl, hr', hs⟩ := compare_independent B.plus.toRingHom E B.atOrigin a χ
    B.left l.T.origin v u ν.index W π (localPlace ξ) Q.rule (RationalRows.weight Complexity.lie)
    c A.expansion.chart (Y.targets n) D.r D.q D.coord D.etale B.pointL D.point D.principal
    hπ hE eJ e t err ⌊h ^ 2⌋₊ slot Δ hd _ E₁ A.growth_nonneg rfl hsep hcor
    f₀ C C' r hr hC' hC loc ha
  exact ⟨qb, f₁, hl, D.original χ (qb.comp inc) hr', hs⟩

local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) (B.right ∘ ν.coord)

/-- Use the actual truncation, level, time, unchanged passive
arguments and conjugation supplied by the marked sample. -/
theorem compare_tape
    (hB : ∃ h : l.T.R, IsUnit (B.right h) ∧
      (MvPolynomial.aeval (R := k)
        (algebraMap l.T.R (Localization.Away h) ∘ ν.coord)).toRingHom.Etale)
    (hc : A.Centered) (n : ℕ) (v : l.T.R →ₐ[k] k)
    (g : qbar ≃ₐ[ℚ] qbar) (φ : k →+* qbar) (hg : ∀ x : Q.ground.F, g (Q.ground.φ x) = φ x.val)
    (ξ : qbar →+* PadicAlgCl p) {R₀ h ε η : ℝ}
    {S : Bottom} (W : Coords S) (π : S.A →+* ringC) (hπ : π (W.u 0) = 0)
    {J L : Type} [Fintype J] [Fintype L] {b : Axes L}
    {E₀ : IntermediateField ℚ qbar} (hE : ∀ x, Q.ground.φ x ∈ E₀)
    (eJ : J → ℕ+) (e : L → ℕ+) (t : J) (err : ν.J ↪ J) (ht : t ∉ Set.range err)
    (Δ : ν.J → L) (hd : ∀ i, Δ i ∈ b.free) (E₁ : IntermediateField ℚ qbar)
    (z₀ : J → ℂ_[p]) :
    let χ := g.symm.toRingEquiv.toRingHom.comp φ
    let ω := (localPlace ξ).cHom
    Y.Corrects n R₀ h ε ω (fun i => χ (v (u (ν.index i)))) →
    (∀ x : l.T.R →+* qbar, x.comp (algebraMap k l.T.R) = χ →
      (∀ i, ‖ω (x (u i)) - ω (χ (l.T.origin (u i)))‖ ≤ η) →
      (∀ i, x (u (ν.index i)) = χ (v (u (ν.index i)))) → x = χ.comp v.toRingHom) →
    letI := coordinates (k := k) B.plus.toRingHom E args
    let slot : ν.J → Slots σ ρ P.a ⊕ τ := fun j => .inl (.inl (ν.index j))
    let f := Axes.arc Q.rule (RationalRows.weight Complexity.lie) c A.expansion.chart
      (Y.targets n) E₀ eJ e t err ⌊h ^ 2⌋₊ slot Δ hE hd
    let b₁ := Axes.common E₁ e Δ hd
    ∃ z' : J → ℂ_[p], (∀ j, j ≠ t → j ∉ Set.range err → z' j = z₀ j) ∧
      Corrected ⟨p, Fact.out⟩ c ⌊h ^ 2⌋₊ R₀ h ε (ω.comp Q.ground.φ) (Y.arc n ∘ slot)
        t err eJ (algebraMap k ℂ_[p] Q.rule.t.val) (fun i => ω (χ (v (u (ν.index i))))) z' ∧
      ∀ a : Sol B.atOrigin.toRingHom ringC,
        let qa := origin B.plus.toRingHom B.atOrigin χ a
        ∀ (f₀ : Lift k qa (some : vars → Option vars))
          (C : Control f₀.map (π ∘ W.u)) (C' : Control (marked W (qa.comp π)) W.u)
          (r : ℝ), 0 ≤ r → chartDepth W.Var (C'.slope (localPlace ξ)) 0 ≤ r →
          chartDepth vars (C.slope (localPlace ξ)) r ≤ R₀ →
          Locates f₀ (fun i => inc (B.left (u i))) η R₀ →
          ∃ (qb : ringC →+* qbar) (f₁ : Lift k qb (freeze : vars → Option ν.J)),
            qb.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom ∧
            qb.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom ∧
            (∀ x, spec ω z' (f₀.read f x) = up ω (f₁.read b₁ x)) ∧
            (∀ x, spec ω z' ((f.plug (f₀.increments W π)).run (W.baseSeries (qa.comp π) x)) =
              up ω ((b₁.plug (f₁.increments W π)).run (W.baseSeries (qb.comp π) x))) :=
  Y.compare_tape_at (R₀ := R₀) (h := h) (ε := ε) (η := η) (b := b) (E₀ := E₀)
    B E (B.standardRight ν.coord_zero hB) hc n v g φ hg ξ W π hπ hE eJ e t err ht Δ hd E₁ z₀

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation
