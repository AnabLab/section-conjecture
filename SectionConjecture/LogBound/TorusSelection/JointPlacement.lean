import SectionConjecture.LogBound.TorusSelection.PlacedFrames
import SectionConjecture.LogBound.TorusSelection.JoinedTables

/-!
# One chart for the slot, composite, horizontal and middle systems

The horizontal and middle copies live on the same desk. Start with
the realization preserving the composite frames. Then read all
horizontal projections on this very realization, with a single change
of place. Trmark 155–220.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts TorusExpansion
open scoped Polynomial

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family} {e : Setup l}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {ε : ℝ}

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open FormalFlags Transport Matrix AlgebraicGeometry EtalePathAction
open SeedEstimates.CircleSeed.GeometricTree.Ordinary LevelTorsors

attribute [local instance] Clarity.holds


namespace Horizontal.Sources

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
  {ok : Inputs P} {D : Subtype P} {ι : Type} [Finite ι] {μ : Type} [Finite μ]
  (A : Sources ok D ι) {H : Horizontal B} (E : H.Placement D.1)
  (Fm : μ → SeedFrames D.1) {S : SeedInput B ε} (Y : SeedSystems S H.emb)


variable {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    {S₀ : SeedBase B H.emb} (T : S₀.Tables e)

/-- Add every actual middle frame before choosing the translated graph.
The input `Y` lists the ordinary slots. The ordered presentations of
the codes appear separately in `T` with their own prescribed towers. -/
theorem with_tables (hi : IsUnit ((B.chart.y n).val - 1)) (hB : Nonempty B.Fibre)
    (δ : D.1.A →+* B.ring) (hd : H.spec.comp E.ψ = δ) (marks : B.Fibre → D.1.Mark)
    (hm : ∀ u, D.1.eval (marks u) = H.emb.comp (u.toRingHom.comp δ)) :
    let S' := S.join (T.pinned ε)
    let Y' := Y.join (T.systems ε)
    ∃ r : (S'.withDesks H (ι ⊕ μ)).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb,
      (S'.withDesks H (ι ⊕ μ)).Translated H.emb n r ∧
      ∃ (R : (A.systemsWith E Fm Y').Realization r) (C : ArcChart l (fun g : e.Y => g.val)),
        T.KeepsRecord (A.desksWith E Fm) Y r R ∧
        (∀ t : S₀.Seed, ∃ W : (T.D t).OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb,
          W.P = r.P ∧ W.w = (T.tour t).w) ∧
        (∀ (base : StageAt e → FI) (budget : StageAt e → ℕ)
            (energy bound extra : StageAt e → ℝ),
          Prefix (PrefixChart (S'.withDesks H (ι ⊕ μ)) H.emb n (A.systemsWith E Fm Y')
            r C base budget energy bound extra)) ∧
        ∀ g : k ≃+* k, A.FixedWith E Fm Y' R g →
        ∃ φ : ℂ ≃+* ℂ, φ.toRingHom.comp H.emb = H.emb.comp g.toRingHom ∧
          A.ReadsWith E Fm Y' R g marks φ := by
  intro S' Y'
  obtain ⟨r, hr, R, keep, read⟩ := T.on_joint_record (A.desksWith E Fm) Y n hi hB
  obtain ⟨C⟩ := ArcChart.exists_at_origin (l := l) e.gen
  refine ⟨r, hr, R, C, keep, fun t => (read t).2, ?_, fun g fix => ?_⟩
  · exact prefix_chart (S'.withDesks H (ι ⊕ μ)) H.emb n (A.systemsWith E Fm Y') r C hr ⟨R⟩
  obtain ⟨φ, hφ, _⟩ := LiftPairing.paired_root_returns H.emb (H.emb.comp g.toRingHom)
  exact ⟨φ, hφ, A.readWith E Fm Y' R hr g δ hd marks hm fix φ hφ⟩

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
