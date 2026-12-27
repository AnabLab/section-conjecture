import SectionConjecture.LogBound.TorusExpansion.TapeLieFrame
import SectionConjecture.LogBound.TorusExpansion.ArcSources
import SectionConjecture.LogBound.TorusCharts.ActualValues
import SectionConjecture.LogBound.TorusSelection.GateTasks
import SectionConjecture.LogBound.JointPlan.Centres.DisplayBand
import SectionConjecture.LogBound.PeriodFlags.RelativeFlag

/-!
# Register and logarithm on a fixed translated chart

For #2098, trperiod 1097–1131 and 1238–1256, trrank 66–99. Given a routed
cover, keep its separated entry in the order of the gate tape. The basis
and logarithm use the same arc source, before any interpolation.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion

open SAV AV TorusCharts Counterexample Counterexample.Coordinates
open OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] [CharZero k]
  {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original} {P : Projector G p} {l : o.Charts P}
  {σ ρ : Type} {u : σ → l.T.R} [Finite σ] [Finite ρ] {h n : ℕ}

/-- Transfer the same logarithm through the dimension equality of the chart. -/
theorem ArcSource.LogOn.reindex {S : ArcSource l u} {V : Values l.T (Fin n)}
    {z : ρ → l.T.R} {lie : Fin h ↪ ρ ⊕ Fin P.a}
    {log : Fin h → MvPowerSeries (Fin h) k} {e : h = n}
    (hl : S.LogOn V z (finCongr e).toEmbedding lie log) :
    S.LogOn (V.reindex (finCongr e)) z (Function.Embedding.refl _) lie log := by
  subst n
  exact hl

end SectionConjecture.LogBound.TorusExpansion
namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV AV Vertical TorusCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}

variable {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L'] {B : Centre U N K L'}
  {J I H : Type} {D : B.Paths J I H} {σ : k →+* ℂ} {ι : Type} {z : ι → l.T.R}

open TorusExpansion
variable [Finite ι]

omit [Algebra.IsAlgebraic ℚ k] in
/-- Keep the chart coordinates and selected primitive in the same
order for every later coding field and interpolation. -/
theorem actual_log (r : D.OnCover l.sectionAtZero z σ) (S : ArcSource l z) :
    ∃ (h : 2 * f.π.a = S.r) (D₀ : Module.Basis (Fin S.r) k l.φ.W.E.total.ratLie)
      (lie : Fin S.r ↪ ι ⊕ Fin f.π.a),
      (∀ i, lie i = Sum.map S.b.index id (S.order.symm i)) ∧
      (∀ i, RegularForms.entries S.primitive z (lie i) = S.primitive.series i) ∧
      (∀ v : l.φ.W.E.total.ratLie, ∃ w : l.T.R →ₐ[k] DualNumber k,
        (∀ a, w a = ⟨l.T.origin a, ∑ j, S.b.slope a j * D₀.equivFun v (S.order (.inl j))⟩) ∧
        v.dualPt.val =
          (show l.φ.W.E.total.pt (base k (DualNumber k)) from
            FormalExtension.split l.sectionAtZero w
              (fun j => ⟨0, D₀.equivFun v (S.order (.inr j))⟩)).val) ∧
      ∃ log, S.LogOn (actualValues r) z (Function.Embedding.refl _)
        ((finCongr h).toEmbedding.trans lie) log := by
  obtain ⟨hr, E, lie, eq, he, hv⟩ := tapeLieFrameGoal l.φ.W l.sectionAtZero S.b S.order
  have h := (hr.trans (chart_arity f.π.toProjector)).symm
  obtain ⟨log, hl⟩ := S.centre_log B r.P r.presentation z ((finCongr h).toEmbedding.trans lie)
  exact ⟨h, E, lie, eq, he S.primitive, hv, log, hl.reindex⟩

namespace Coverage

open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Groups
open JointPlan.Centres

variable {e : Setup l}

/-- Extend the already chosen integral register by the two flag blocks. The
translated coordinates, their presentation and the shared display band are
fixed before any local tolerance or working disk. -/
def RegisterAt.onCover (a : StageAt e)
    (r : D.OnCover l.sectionAtZero (fun y : e.Y => y.val) σ)
    (base : FI) (P : ℕ) (energy bound extra : ℝ) : RegisterAt a where
  V := actualValues r
  F := actualPresentation r
  W := FI.of (base.α ⊕ PeriodFlags.Ix (2 * f.π.a) a.d a.R₀)
  band := displayBand a.R₀ P energy bound extra

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The selected coordinate of the separated centre stays the anchor of the
reindexed chart, including its value at the origin. -/
theorem RegisterAt.onCover_anchor (a : StageAt e)
    (r : D.OnCover l.sectionAtZero (fun y : e.Y => y.val) σ)
    (base : FI) (P : ℕ) (energy bound extra : ℝ)
    (i : _) (hu : IsUnit ((r.P.values.coord i).val - 1)) (hi : r.P.values.atOrigin i ≠ 1) :
    let u := RegisterAt.onCover a r base P energy bound extra
    let j := (chartIndex (f := f)).symm i
    IsUnit ((u.V.coord j).val - 1) ∧ u.V.atOrigin j ≠ 1 := by
  intro u j
  change IsUnit ((r.P.values.coord (chartIndex j)).val - 1) ∧
    r.P.values.atOrigin (chartIndex j) ≠ 1
  rw [show chartIndex j = i from (chartIndex (f := f)).apply_symm_apply i]
  exact ⟨hu, hi⟩

end Coverage

end
end SectionConjecture.LogBound.TorusSelection
