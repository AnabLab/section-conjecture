import SectionConjecture.LogBound.TorusSelection.ReferenceSeats

/-!
# One reference mark for all factors of a placement

Trmark 188–211 and 299–318. At a prescribed lift each horizontal
vertex projects to the location of the chosen desk mark. Transport
from that mark to each individual lifted mark gives the comparisons
to impose on the reference tuple. This retains the integral transport
at the plan end of the openings as well.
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

local notation "input₀" => S.withDesks H (ι ⊕ μ)

include hr in
omit [Algebra.IsAlgebraic ℚ k] [Fintype (S.withDesks H (ι ⊕ μ)).Seed]
  [DecidableEq (S.withDesks H (ι ⊕ μ)).Seed] [∀ i, Fintype (verticesD (S.withDesks H (ι ⊕ μ)) i)]
  [∀ i, DecidableEq (verticesD (S.withDesks H (ι ⊕ μ)) i)] [Nontrivial (r.P.Cover B.ring)] in
/-- Every vertex used as a source or target of a horizontal arrow is ordinary. -/
theorem reference_ordinary (x : ι ⊕ μ) (j : Routes.Vertex Unit Empty 0) :
    (R.lines.line (slotD S H x)).M.centre j ∉ (R.lines.line (slotD S H x)).M.line.holes :=
  (A.desksWith E Fm x).ordinary Y (Horizontal.Desk.focus (A.desksWith E Fm) Y R x)
    (SeedInput.focus_translated x hr) j

variable (m₀ : D.1.Mark)
  (hm : D.1.eval m₀ = H.emb.comp
    ((r.P.fibreEquiv B.ring origin).toRingHom.comp (H.spec.comp E.ψ)))

include hm in
set_option maxHeartbeats 400000 in
omit [Algebra.IsAlgebraic ℚ k] in
/-- The equality for the dock uses the actual pass of the chosen factor. -/
theorem reference_location (x : ι ⊕ μ) (j : Routes.Vertex Unit Empty 0)
    (hc : (R.lines.line (slotD S H x)).M.centre j ∉ (R.lines.line (slotD S H x)).M.line.holes) :
    D.1.loc m₀ = D.1.loc ((A.deskPass E Fm Y R x).lift
      (R.lines.referenceMark R.frames levels e₀ he₀ origin ⟨slotD S H x, j⟩ hc)) := by
  rw [Pass.loc_lift]
  let v := (⟨slotD S H x, j⟩ : Σ t, verticesD (input₀) t)
  have base := R.lines.reference_base R.frames levels e₀ he₀ origin v hc
  have loc := R.lines.referenceMark_loc R.frames levels e₀ he₀ origin v hc
  apply Sol.ext
  intro z
  refine (RingHom.congr_fun hm z).trans ?_
  have h := RingHom.congr_fun (A.spread_base E Fm Y R x) z
  refine (congrArg (H.emb.comp (r.P.fibreEquiv B.ring origin).toRingHom) h.symm).trans ?_
  refine (RingHom.congr_fun base ((R.base (slotD S H x)).ψ z)).symm.trans ?_
  exact (RingHom.congr_fun loc _).trans
    (congrArg _ (RingHom.congr_fun (A.deskPass_ψ E Fm Y R x) z).symm)

/-- The integral change on the joint family. A non-horizontal seed
takes its own reference frame. -/
def referenceDocks : ∀ t : (input₀).Seed, verticesD (input₀) t → GL (R.frames t).I ℤ_[2]
  | .inl x, j => (A.framesWith Fm x).integral.trZ m₀ _
      (D.1.dock (A.reference_location E Fm Y R (he₀ := he₀) origin m₀ hm x j
        (A.reference_ordinary E Fm Y R hr x j)))
  | .inr _, _ => 1

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
