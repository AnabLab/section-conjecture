import SectionConjecture.LogBound.TorusSelection.PlacedFrames
import SectionConjecture.LogBound.TraceCharts.TipArrows

/-!
# Central arrows between two factors on one placement

(P1) of the H certificate (#2120): the endpoint readings of a central arrow between two factors
of the joint graph (oai-miner, design A). The original horizontal systems and the middle systems
of the generating diagram all sit on one placement `E` of the Hall `D.1` (`PlacedFrames`). For
two such factors `x`, `x'` and a vertex of the line of each:

* `Sources.deskPass`: the pass from the cage of the line of a factor to `D.1`, through the
  projection of the placement (`Desk.toDesk`).
* `Sources.frames_system_deskPass`: the system of a factor on its line is the pullback of its
  system on `D.1` along this pass.
* `Sources.spread_base`: in the spread, the base of every factor reads `D.1` as `H.spec ∘ E.ψ`
  (`base_eq`, `toSpread_eq`).
* `Sources.deskPass_common`: **the common projection.** On the base of the actual desk of the
  two vertices, the two passes read `D.1` the same way. It is proved in the desk base, before
  localization, by `deskInl`, `deskInr` and `spread_base`.
* `Sources.placedArrow`: the central arrow of a matrix intertwining the integral transports of
  the two systems on `D.1` along every route. For a cleared arrow of the plan between two
  integral vertices this is `Arrow.cleared_route` (#5199). The desk loops of both vertices are
  sent to one desk loop of `D.1`, so the intertwining holds for every loop of the actual desk.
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

private abbrev slotP {ι μ : Type} [Finite ι] [Finite μ] (S : SeedInput B ε) (H : Horizontal B)
    (x : ι ⊕ μ) : (S.withDesks H (ι ⊕ μ)).Seed :=
  Sum.inl x

private abbrev verticesP (I : SeedInput B ε) (i : I.Seed) :=
  Routes.Vertex (I.E i) (I.A i) (I.depth i)

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
  {ok : Inputs P} {D : Subtype P} {ι : Type} [Finite ι] {μ : Type} [Finite μ]
  (A : Sources ok D ι) {H : Horizontal B} (E : H.Placement D.1)
  (Fm : μ → SeedFrames D.1) {S : SeedInput B ε} (Y : SeedSystems S H.emb)
  {r : (S.withDesks H (ι ⊕ μ)).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
  (R : (A.systemsWith E Fm Y).Realization r)

/-- The pass of a factor of the joint graph to the Hall of the placement, through the
projection of the placement. -/
def deskPass (x : ι ⊕ μ) : Pass (R.lines.line (slotP S H x)).cage.W D.1 :=
  (A.desksWith E Fm x).toDesk Y (Horizontal.Desk.focus (A.desksWith E Fm) Y R x)

omit [Algebra.IsAlgebraic ℚ k] in
/-- The system of a factor on its line is the pullback of its system on `D.1` along the pass. -/
theorem frames_system_deskPass (x : ι ⊕ μ) :
    (R.frames (slotP S H x)).system = (A.framesWith Fm x).system.pull (A.deskPass E Fm Y R x) :=
  ((A.framesWith Fm x).system.pull_comp _ _).symm

omit [Algebra.IsAlgebraic ℚ k] in
/-- The pass of a factor reads `D.1` through the base of its line. -/
theorem deskPass_ψ (x : ι ⊕ μ) :
    (A.deskPass E Fm Y R x).ψ = (R.lines.line (slotP S H x)).cage.baseHom.ψ.comp (R.base (slotP S H x)).ψ :=
  congrArg Hom.ψ
    ((A.desksWith E Fm x).toDesk_base Y (Horizontal.Desk.focus (A.desksWith E Fm) Y R x))

omit [Algebra.IsAlgebraic ℚ k] in
/-- In the spread, the base of every factor reads `D.1` as `H.spec ∘ E.ψ`. -/
theorem spread_base (x : ι ⊕ μ) :
    (R.lines.line (slotP S H x)).M.D.toSpread.comp (R.base (slotP S H x)).ψ = H.spec.comp E.ψ :=
  (congrArg (fun φ => φ.comp (R.base (slotP S H x)).ψ) (MovingChart.toSpread_eq _)).trans
    (congrArg (fun φ => H.spec.comp φ) (R.base_eq (slotP S H x)))

variable [Fintype (S.withDesks H (ι ⊕ μ)).Seed] [DecidableEq (S.withDesks H (ι ⊕ μ)).Seed]
  [∀ i, Fintype (verticesP (S.withDesks H (ι ⊕ μ)) i)]
  [∀ i, DecidableEq (verticesP (S.withDesks H (ι ⊕ μ)) i)]
  [Nontrivial (r.P.Cover B.ring)]
  {levels : (S.withDesks H (ι ⊕ μ)).Seed → ℕ} {e₀ : ℕ+}
  {he₀ : ∀ i, Nat.card (GL (R.frames i).I (ZMod (2 ^ levels i))) ∣ e₀.val}

omit [Algebra.IsAlgebraic ℚ k] [Fintype (S.withDesks H (ι ⊕ μ)).Seed]
  [∀ i, Fintype (verticesP (S.withDesks H (ι ⊕ μ)) i)] in
/-- **The common projection.** On the base of the actual desk of two vertices of factors on the
placement, the passes of the two factors read `D.1` the same way. -/
theorem deskPass_common (x x' : ι ⊕ μ) {j₁ : verticesP (S.withDesks H (ι ⊕ μ)) (slotP S H x)}
    {j₂ : verticesP (S.withDesks H (ι ⊕ μ)) (slotP S H x')}
    (hc : (R.lines.line (slotP S H x)).M.centre j₁ ∉ (R.lines.line (slotP S H x)).M.line.holes)
    (hc₂ : (R.lines.line (slotP S H x')).M.centre j₂ ∉ (R.lines.line (slotP S H x')).M.line.holes) :
    ((R.lines.actualDesk R.frames levels e₀ he₀ ⟨slotP S H x, j₁⟩ ⟨slotP S H x', j₂⟩).tipBase hc).comp
        (A.deskPass E Fm Y R x).ψ =
      ((R.lines.actualDesk R.frames levels e₀ he₀ ⟨slotP S H x, j₁⟩ ⟨slotP S H x', j₂⟩).tipBase₂ hc₂).comp
        (A.deskPass E Fm Y R x').ψ := by
  rw [A.deskPass_ψ E Fm Y R x, A.deskPass_ψ E Fm Y R x']
  have h₁ := SeedLines.actualDesk_tipBase_base (a := R.lines) (F := R.frames) (levels := levels)
    (e₀ := e₀) (he₀ := he₀) (v₁ := ⟨slotP S H x, j₁⟩) (v₂ := ⟨slotP S H x', j₂⟩) hc
  have h₂ := SeedLines.actualDesk_tipBase₂_base (a := R.lines) (F := R.frames) (levels := levels)
    (e₀ := e₀) (he₀ := he₀) (v₁ := ⟨slotP S H x, j₁⟩) (v₂ := ⟨slotP S H x', j₂⟩) hc₂
  have h₃ := SeedLines.deskInl_comp_eq (a := R.lines) (R.base (slotP S H x)).ψ (R.base (slotP S H x')).ψ
    ((A.spread_base E Fm Y R x).trans (A.spread_base E Fm Y R x').symm)
  refine RingHom.ext fun z => ?_
  exact (RingHom.congr_fun h₁ ((R.base (slotP S H x)).ψ z)).trans
    ((congrArg (algebraMap _ (R.lines.Desk ⟨slotP S H x, j₁⟩ ⟨slotP S H x', j₂⟩))
      (RingHom.congr_fun h₃ z)).trans
      (RingHom.congr_fun h₂ ((R.base (slotP S H x')).ψ z)).symm)

/-- **The central arrow between two factors on the placement.** At a complex point `u` of the
actual desk of two vertices of the lines of the factors `x`, `x'`, over marks `s₁`, `s₂`: a
matrix `C` intertwining the integral transports of the two systems on `D.1` along every route
(for a cleared arrow of the plan: `Arrow.cleared_route`) gives the central arrow of
`trZ₂ (dock) * C`, the dock running between the two lifted marks in `D.1`. -/
def placedArrow (x x' : ι ⊕ μ) {j₁ : verticesP (S.withDesks H (ι ⊕ μ)) (slotP S H x)} {j₂ : verticesP (S.withDesks H (ι ⊕ μ)) (slotP S H x')}
    (hc : (R.lines.line (slotP S H x)).M.centre j₁ ∉ (R.lines.line (slotP S H x)).M.line.holes)
    (hc₂ : (R.lines.line (slotP S H x')).M.centre j₂ ∉ (R.lines.line (slotP S H x')).M.line.holes)
    {u : (R.lines.actualDesk R.frames levels e₀ he₀ ⟨slotP S H x, j₁⟩ ⟨slotP S H x', j₂⟩).R₀ →+* ℂ}
    {s₁ : (R.lines.line (slotP S H x)).cage.W.Mark} {s₂ : (R.lines.line (slotP S H x')).cage.W.Mark}
    (hs₁ : u.comp ((R.lines.actualDesk R.frames levels e₀ he₀ ⟨slotP S H x, j₁⟩
      ⟨slotP S H x', j₂⟩).tipBase hc) = ((R.lines.line (slotP S H x)).cage.W.loc s₁).toRingHom)
    (hs₂ : u.comp ((R.lines.actualDesk R.frames levels e₀ he₀ ⟨slotP S H x, j₁⟩
      ⟨slotP S H x', j₂⟩).tipBase₂ hc₂) = ((R.lines.line (slotP S H x')).cage.W.loc s₂).toRingHom)
    {K : ℕ} (le₁ : K ≤ levels (slotP S H x)) (le₂ : K ≤ levels (slotP S H x'))
    (C : Matrix (A.framesWith Fm x').I (A.framesWith Fm x).I ℤ_[2])
    (hC : ∀ s t r, C * ((A.framesWith Fm x).integral.trZ s t r).val =
      ((A.framesWith Fm x').integral.trZ s t r).val * C) :
    R.lines.CentralArrow R.frames levels e₀ he₀ ⟨slotP S H x, j₁⟩ ⟨slotP S H x', j₂⟩ :=
  SeedLines.PairComparison.arrowOfHall hc hc₂ hs₁ hs₂ (A.framesWith Fm x).integral
    (A.framesWith Fm x').integral (A.deskPass E Fm Y R x) (A.deskPass E Fm Y R x')
    (A.frames_system_deskPass E Fm Y R x) (A.frames_system_deskPass E Fm Y R x')
    (A.deskPass_common E Fm Y R x x' hc hc₂) le₁ le₂ C hC

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
