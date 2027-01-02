import SectionConjecture.LogBound.TorusSelection.ReferenceDocks
import SectionConjecture.LogBound.TorusSelection.FrameArrow

/-!
# The integral arrows of the placement at the chosen fibre

Trmark 188–211 and 299–318. The mark of the desk is common to the
two systems. The room points have the two prescribed dock comparisons.
Consequently every integral intertwiner reads its reduction, even when
the lifted marks of its endpoints differ.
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

private abbrev slotD {ι μ : Type} [Finite ι] [Finite μ] (S : SeedInput B ε) (H : Horizontal B)
    (x : ι ⊕ μ) : (S.withDesks H (ι ⊕ μ)).Seed :=
  Sum.inl x

private abbrev verticesD (I : SeedInput B ε) (i : I.Seed) :=
  Routes.Vertex (I.E i) (I.A i) (I.depth i)

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
  {ok : Inputs P} {D : Subtype P} {ι : Type} [Finite ι] {μ : Type} [Finite μ]
  (A : Sources ok D ι) {H : Horizontal B} (E : H.Placement D.1)
  (Fm : μ → SeedFrames D.1) {S : SeedInput B ε} (Y : SeedSystems S H.emb)
  {r : (S.withDesks H (ι ⊕ μ)).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
  (R : (A.systemsWith E Fm Y).Realization r)
variable [Fintype (S.withDesks H (ι ⊕ μ)).Seed] [DecidableEq (S.withDesks H (ι ⊕ μ)).Seed]
  [∀ i, Fintype (verticesD (S.withDesks H (ι ⊕ μ)) i)]
  [∀ i, DecidableEq (verticesD (S.withDesks H (ι ⊕ μ)) i)]
  [Nontrivial (r.P.Cover B.ring)]
  {levels : (S.withDesks H (ι ⊕ μ)).Seed → ℕ} {e₀ : ℕ+}
  {he₀ : ∀ i, Nat.card (GL (R.frames i).I (ZMod (2 ^ levels i))) ∣ e₀.val}

open SeedLines
variable (origin : Sol r.P.zeroPoint (r.P.Cover B.ring))
  {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
  (hr : (S.withDesks H (ι ⊕ μ)).Translated H.emb n r)


variable (m₀ : D.1.Mark)
  (hm : D.1.eval m₀ = H.emb.comp
    ((r.P.fibreEquiv B.ring origin).toRingHom.comp (H.spec.comp E.ψ)))

variable (embedding : k →+* qbar) (σ₀ : qbar →+* ℂ) (hσ : σ₀.comp embedding = H.emb)

/-- Construct the frame data over the prescribed lift, before choosing
the arrows, openings or auxiliary columns. -/
def frameOrigin : R.lines.FrameOrigin R.frames levels e₀ he₀ where
  origin := origin
  embedding := embedding
  σ₀ := σ₀
  hσ := hσ
  dock v := A.referenceDocks E Fm Y R (he₀ := he₀) origin hr m₀ hm v.1 v.2

local notation "p₀" => A.frameOrigin E Fm Y R (he₀ := he₀) origin hr m₀ hm embedding σ₀ hσ

omit [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- The matrix of any integral intertwiner at the joint tuple. Both
comparisons occur in the same witness for the pair. -/
theorem reference_edge (x x' : ι ⊕ μ) {j₁ j₂ : Routes.Vertex Unit Empty 0}
    (hc : (R.lines.line (slotD S H x)).M.centre j₁ ∉ (R.lines.line (slotD S H x)).M.line.holes)
    (hc₂ : (R.lines.line (slotD S H x')).M.centre j₂ ∉ (R.lines.line (slotD S H x')).M.line.holes)
    {K' : ℕ} (le₁ : K' ≤ levels (slotD S H x)) (le₂ : K' ≤ levels (slotD S H x'))
    (M : Matrix (A.framesWith Fm x').I (A.framesWith Fm x).I ℤ)
    (hM : ∀ s t r, M.map (Int.castRingHom ℤ_[2]) * ((A.framesWith Fm x).integral.trZ s t r).val =
      ((A.framesWith Fm x').integral.trZ s t r).val * M.map (Int.castRingHom ℤ_[2])) :
    let q := R.lines.referenceSeat R.frames levels e₀ he₀ origin
      (v₁ := ⟨slotD S H x, j₁⟩) (v₂ := ⟨slotD S H x', j₂⟩) hc hc₂
    ReadsAtMark R.lines R.frames levels e₀ he₀ origin (p₀).vertex
      (SpreadIncidence.ofCentralArrow R.lines R.frames levels e₀ he₀
        (A.placedArrow E Fm Y R x x' (j₁ := j₁) (j₂ := j₂) hc hc₂ q.hs₁ q.hs₂ le₁ le₂
          (M.map (Int.castRingHom ℤ_[2])) hM))
      (M.map (Int.castRingHom (ZMod (2 ^ K')))) := by
  intro q
  have key := (p₀).intertwiner (v₁ := ⟨slotD S H x, j₁⟩) (v₂ := ⟨slotD S H x', j₂⟩)
    (m₀ := m₀) hc hc₂
    (A.framesWith Fm x).integral (A.framesWith Fm x').integral
    (A.deskPass E Fm Y R x) (A.deskPass E Fm Y R x')
    (A.frames_system_deskPass E Fm Y R x) (A.frames_system_deskPass E Fm Y R x')
    (A.deskPass_common E Fm Y R x x' (j₁ := j₁) (j₂ := j₂) hc hc₂) le₁ le₂ M hM
    (A.reference_location E Fm Y R (he₀ := he₀) origin m₀ hm x j₁ hc)
    (A.reference_location E Fm Y R (he₀ := he₀) origin m₀ hm x' j₂ hc₂)
    rfl rfl
  exact key

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
