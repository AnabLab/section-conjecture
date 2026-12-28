import SectionConjecture.LogBound.TorusSelection.GatePrefix

/-!
# The arc chart: the witnesses of an arc source before its scale

Doubt 13 (#3672), Prefix step 4 and its use by Local. Trperiod 779–855 and 946–969,
trrank 66–99. The inverse chart, the order and the primitive determine the Lie frame of
the flag (`tapeLieFrameGoal`), and are chosen once, after the translated cover and before
the stages. The clearing factor `a` is chosen later, with the rational rows, by
`exists_for_with_series_at`: `ArcSource.Matches` and `ArcSource.LogOn` use it through the
scaling `a ^ 2`, so it cannot be fixed with the chart.

* `ArcChart l u`: an `ArcSource` without its scale; `ArcChart.source C a ha` adds it.
* `ArcChart.exists_at_origin`: a chart exists.
* `ArcChart.exists_for_with_series`: for a fixed chart, the scale, the rational rows and the
  interpolants of the scalar tape, with the source `C.source a ha` for every coding field.
* `Coverage.actual_log_chart`: on a fixed cover, one Lie frame and one embedding from the
  chart alone, and the formal logarithm for the source of every scale.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

noncomputable section

open SAV Filter Topology AV AV.Local SmallDivision Division TorusCharts TorusSamples
open Counterexample Counterexample.Original.Charts Vertical.Coefficients Counterexample.Coordinates
open OAI.NumberTheory.Transcendence Arith PeriodBounds MovingGates.Radial
open InverseChart FormalExtension Vertical.Family

attribute [local instance] completedAlgebra

variable {k : Type} [Field k] [CharZero k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ τ ρ : Type} {u : σ → l.T.R} {V : Values l.T τ}

/-- **The arc chart.** The choices of an arc source on the original chart that determine
the Lie frame: the inverse, the order of the two blocks and the primitive. The clearing
factor is not part of it. -/
structure ArcChart (l : o.Charts P) (u : σ → l.T.R) where
  b : Parameters l.T.origin u
  f : l.T.R →ₐ[k] b.Series
  inverse : b.IsInverse f
  r : ℕ
  order : b.J ⊕ Fin P.a ≃ Fin r
  primitive : Primitive l.sectionAtZero order

namespace ArcChart

/-- The arc source of a chart with a clearing factor. -/
def source (C : ArcChart l u) (a : ℕ) (ha : 0 < a) : ArcSource l u :=
  ⟨C.b, C.f, C.inverse, C.r, C.order, C.primitive, a, ha⟩

/-- The chart of an arc source. -/
def ofSource (S : ArcSource l u) : ArcChart l u :=
  ⟨S.b, S.f, S.inverse, S.r, S.order, S.primitive⟩

omit [CharZero k] in
/-- An arc source is the source of its chart at its own scale. -/
theorem ofSource_source (S : ArcSource l u) : (ofSource S).source S.a S.pos = S := rfl

variable [Finite σ]

/-- A chart exists: an inverse at the origin, the enumeration of the two blocks and the
primitive for that order. -/
theorem exists_at_origin (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    Nonempty (ArcChart l u) := by
  let := Fintype.ofFinite σ
  obtain ⟨b, f, hf, _⟩ := at_origin l.T u hu
  obtain ⟨A⟩ := Vertical.Family.law l.sectionAtZero ℂ_[p]
  let e := Fintype.equivFin (b.J ⊕ Fin P.a)
  obtain ⟨R⟩ := FormalExtension.primitive l.sectionAtZero e hf A
  exact ⟨⟨b, f, hf, _, e, R⟩⟩

variable [Algebra.IsAlgebraic ℚ k] [Finite ρ] [Finite τ]

/-- **The scalar tape for a fixed chart.** The clearing factor and the rational rows are
chosen before the coding field, and the source `C.source a ha` is the same for every field
(`exists_for_with_series_at`). -/
theorem exists_for_with_series [IsAlgClosed k] (C : ArcChart l u) (U₀ : V.Presentation u)
    (z : ρ → l.T.R) (hu : Algebra.adjoin k (Set.range u) = ⊤) :
    ∃ (a : ℕ) (ha : 0 < a) (E : RationalRows.Extra (U₀.slots ρ P.a)),
      ∀ (K : IntermediateField ℚ k) [FiniteDimensional ℚ K],
      ∃ K₀ : IntermediateField ℚ k, K ⊔ E.ground.field ≤ K₀ ∧ FiniteDimensional ℚ K₀ ∧
      ∀ (I : Finset (PadicAlgCl p)) {N : ℕ}, 0 < N →
      ∃ Q : ArcInput (Reserved.points (Slots σ ρ P.a) τ) K₀ I N,
      ∀ {B : Disk l.T ℂ_[p]} (hv : V.Fits B) {T : Tower l.sectionAtZero u}
        {W : Patch T (PadicAlgCl p)} (hw : Nested W B),
      (∀ i, u i ∈ W.ball.s) → (∀ i, l.T.atZero (PadicAlgCl p) (u i) ∈ field ℚ_[p] I) →
      ∃ A : OnTower Q.ground hv hw z C.b (a ^ 2), (C.source a ha).Matches A ∧
        ∀ c : ℕ, ∃ H ∈ 𝓝 l.zero, ∀ s : l.Multiple, s.tuple ∈ H → ∀ d : LocalData W z I s,
          Nonempty (Interpolation A c d) :=
  exists_for_with_series_at U₀ z hu C.b C.f C.inverse C.order C.primitive

end ArcChart

end

end SectionConjecture.LogBound.TorusExpansion

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV AV Vertical TorusCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L'] {B : Centre U N K L'}
  {J I H : Type} {D : B.Paths J I H} {σ : k →+* ℂ} {ι : Type} {z : ι → l.T.R}

open TorusExpansion

variable [Finite ι]

/-- **One Lie frame for every scale.** On a fixed cover, the chart alone gives the basis
of the Lie algebra, the embedding of its slots and the dual points (`tapeLieFrameGoal`).
For the source of every clearing factor the same embedding carries the formal logarithm
(as in `actual_log`). -/
theorem actual_log_chart (r : D.OnCover l.sectionAtZero z σ) (C : ArcChart l z) :
    ∃ (h : 2 * f.π.a = C.r) (D₀ : Module.Basis (Fin C.r) k l.φ.W.E.total.ratLie)
      (lie : Fin C.r ↪ ι ⊕ Fin f.π.a),
      (∀ i, lie i = Sum.map C.b.index id (C.order.symm i)) ∧
      (∀ i, RegularForms.entries C.primitive z (lie i) = C.primitive.series i) ∧
      (∀ v : l.φ.W.E.total.ratLie, ∃ w : l.T.R →ₐ[k] DualNumber k,
        (∀ t, w t = ⟨l.T.origin t, ∑ j, C.b.slope t j * D₀.equivFun v (C.order (.inl j))⟩) ∧
        v.dualPt.val =
          (show l.φ.W.E.total.pt (base k (DualNumber k)) from
            FormalExtension.split l.sectionAtZero w
              (fun j => ⟨0, D₀.equivFun v (C.order (.inr j))⟩)).val) ∧
      ∀ (a : ℕ) (ha : 0 < a), ∃ log, (C.source a ha).LogOn (actualValues r) z
        (Function.Embedding.refl _) ((finCongr h).toEmbedding.trans lie) log := by
  obtain ⟨hr, E, lie, eq, he, hv⟩ := tapeLieFrameGoal l.φ.W l.sectionAtZero C.b C.order
  have h := (hr.trans (chart_arity f.π.toProjector)).symm
  refine ⟨h, E, lie, eq, he C.primitive, hv, fun a ha => ?_⟩
  obtain ⟨log, hl⟩ := (C.source a ha).centre_log B r.P r.presentation z
    ((finCongr h).toEmbedding.trans lie)
  exact ⟨log, hl.reindex⟩

end
end SectionConjecture.LogBound.TorusSelection
