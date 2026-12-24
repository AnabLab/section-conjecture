import SectionConjecture.LogBound.MarkedJets.Roots

/-!
# One patch and one exponent before the arithmetic choices

Lemma 12.2 (`lem:equations`) on every marked sample. These
choices come before the scale window and the multiple of §12.
Only the open inside the model depends on the latter.
-/

namespace SectionConjecture.LogBound.MarkedJets

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {S : r.Selected E D B W t i} {j : S.C.sample.R.reps}
/-- Choices that depend only on the tower and the list of
horizontal generators in Lemma 12.2. In particular the exponent
precedes the two degrees, the original multiple, and the samples. -/
structure Preparation (T : Tower l.sectionAtZero u) (z : ρ → l.T.R) where
  patch : Patch T ℂ_[p]
  rate : Rate T.forms
  field : IntermediateField ℚ k
  exponent : ℕ
  finite : FiniteDimensional ℚ field
  large : rate.exponent ≤ exponent
  model : ∀ (c : x.Coordinates) (s : l.Multiple) (D : s.Ring c),
    Nonempty (D.ListOnOpen z rate field exponent)

omit [IsAlgClosed k] in
/-- Prepare both the geometric control on the local divisions
and the height control on the unmarked algebraic coordinates. -/
theorem prepare [Algebra.IsAlgebraic ℚ k] [Fintype σ] [Fintype ρ]
    (T : Tower l.sectionAtZero u) (z : ρ → l.T.R) :
    Nonempty (Preparation T z) := by
  obtain ⟨A, -, -⟩ := Patch.exists_for T (Fact.out : p.Prime)
    (Approximation.p_lt_one p) ∅ zero_lt_one
  obtain ⟨a, K, e, hf, he, hm⟩ := Original.Charts.Multiple.Ring.on_model T z
  exact ⟨A, a, K, e, hf, he, hm⟩

/-- Any finer disk and any further restriction inside the
principal open give algebraic solutions for every marked branch.
The denominator conditions hold at all depths. -/
theorem on_disk
    (A : Preparation T z) (hs : A.patch.ball.s ⊆ B.s) (hr : B.r < A.patch.ball.r)
    (D : s.Ring c) :
    ∃ H : D.ListOnOpen z A.rate A.field A.exponent,
      domain H ∈ 𝓝 (D.localPoint : D.S → ℂ_[p]) ∧
      ∀ {E : IntermediateField f.π.F ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
        (S : r.Selected E D B W t i) (j : S.C.sample.R.reps), W ⊆ domain H →
          ∃ v : Point H S j, Nonempty (Roots v) := by
  obtain ⟨H⟩ := A.model c s D
  refine ⟨H, neighborhood H, ?_⟩
  intro E W t i S j hw
  obtain ⟨v⟩ := point H S j hw
  exact ⟨v, roots v A.patch hs hr.le⟩

end
end SectionConjecture.LogBound.MarkedJets
