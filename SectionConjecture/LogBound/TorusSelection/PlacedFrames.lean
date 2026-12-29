import SectionConjecture.LogBound.TorusSelection.JointTickets

/-!
# Horizontal factors with any given frames

Trmark 188–211 and 299–318 (#2120, the H certificate). Every distinct middle
object of the generating diagram, and the hot tensor domain at the home of an
occurrence, keeps a frame of its own on the joint graph (oai-miner, design A).
A placement of the auxiliary line accepts any frames of its desk, not only those
of an arithmetic marking. Adjoin the new middle systems to the original horizontal
systems before translation, on the same placement; the plans are needed only on
the original summand.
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

namespace Horizontal.Placement

variable {H : Horizontal B} {J : Hall} (E : H.Placement J)

/-- The desk of a placement with any given frames on its Hall. The projection is
the one of `marked`; only the frames are free. -/
def withFrames (F : SeedFrames J) : H.Desk where
  D := J
  C := E.C
  ψ := E.ψ
  line_eq := E.line_eq
  const := E.const
  h := DeskProjection.projection E.C
  projection := DeskProjection.projection_hom E.C
  F := F

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
theorem withFrames_F (F : SeedFrames J) : (E.withFrames F).F = F := rfl

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The desk of an arithmetic marking is the desk with the frames of its integral
system. -/
theorem marked_eq_withFrames [Tangent.Current] {K₀ : IntermediateField ℚ ℂ}
    {P : MarkedSystems.Desk K₀ → Prop} {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D}
    {h d r₀ : ℕ} {Z : Panel 2 D.1 (PeriodFlags.Ix h d r₀)}
    {F : ModuleFlag K₀ (PeriodFlags.Ix h d r₀)} {plan : CentralPlan ok D Z F s}
    (a : plan.ArithmeticMarking) (E : H.Placement D.1) :
    E.marked a = E.withFrames (SeedFrames.ofIntegral a.integral) := rfl

end Horizontal.Placement

namespace Horizontal.Sources

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
  {ok : Inputs P} {D : Subtype P} {ι : Type} [Finite ι] {μ : Type} [Finite μ]
  (A : Sources ok D ι) {H : Horizontal B} (E : H.Placement D.1)
  (Fm : μ → SeedFrames D.1) {S : SeedInput B ε} (Y : SeedSystems S H.emb)

/-- The frames of the original horizontal systems (those of their integral systems), then those
of the new middle systems. -/
def framesWith : ι ⊕ μ → SeedFrames D.1 :=
  Sum.elim (fun t => SeedFrames.ofIntegral (A.a t).integral) Fm

/-- The original horizontal systems, then the new middle systems, all on the same
placement. Only the frames depend on the factor; on the original summand the desk is
`E.marked (A.a t)` (`marked_eq_withFrames`). -/
def desksWith (x : ι ⊕ μ) : H.Desk := E.withFrames (A.framesWith Fm x)

/-- Install the original lattices and the frames of the middle systems at once,
before translation. -/
def systemsWith : SeedSystems (S.withDesks H (ι ⊕ μ)) H.emb :=
  Desk.adjoinAll (A.desksWith E Fm) Y

variable {r : (S.withDesks H (ι ⊕ μ)).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
    (R : (A.systemsWith E Fm Y).Realization r)

/-- The single-system comparison of an original horizontal system uses its actual
factor of the joint graph. -/
def atSourceWith (t : ι) :
    ((E.marked (A.a t)).adjoin Y).Realization (SeedInput.focus (.inl t) r) :=
  Desk.focus (A.desksWith E Fm) Y R (.inl t)

omit [Algebra.IsAlgebraic ℚ k] in
/-- On the original summand, the input of the plan is the level of the joint graph. -/
theorem input_levelWith (t : ι) (j : ℕ) :
    (E.pair (A.a t) Y (A.atSourceWith E Fm Y R t) j).U = (R.frames (.inl (.inl t))).level j :=
  rfl

/-- The factor of a middle system, read alone on the joint graph. -/
def atMiddle (q : μ) :
    ((E.withFrames (Fm q)).adjoin Y).Realization (SeedInput.focus (.inr q) r) :=
  Desk.focus (A.desksWith E Fm) Y R (.inr q)

omit [Algebra.IsAlgebraic ℚ k] in
/-- **The frame of a middle system.** At every level, the factor of the joint graph
at a middle system is a frame torsor of that system, pulled back to the realized
line along the actual pass of the desk. -/
theorem middle_level (q : μ) (j : ℕ) :
    IsFrameTorsor ((Fm q).integral.pull
        ((E.withFrames (Fm q)).toDesk Y (A.atMiddle E Fm Y R q))).onAnchorZ j
      ((R.frames (.inl (.inr q))).level j) :=
  (E.withFrames (Fm q)).atLevel Y (A.atMiddle E Fm Y R q) j

local notation "N₁" => r.P.Cover B.ring

/-- Keep the change of algebraic place fixed on the original base values of every
original horizontal copy (`Sources.Fixed`, on the original summand). -/
def FixedWith (g : k ≃+* k) : Prop :=
  ∀ (t : ι) (u : Sol r.P.zeroPoint N₁),
    g.toRingHom.comp (u.toRingHom.comp (R.lines.coverBase (.inl (.inl t)))) =
      u.toRingHom.comp (R.lines.coverBase (.inl (.inl t)))

/-- Both prescribed docks and all ticket readings on each original horizontal factor of
the joint graph with the middle systems (`Sources.Reads`). -/
def ReadsWith (g : k ≃+* k) (marks : B.Fibre → D.1.Mark) (φ : ℂ ≃+* ℂ) : Prop :=
  ∀ t : ι, E.ReadsFixed (A.a t) Y (A.atSourceWith E Fm Y R t) g marks φ

variable {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}

omit [Algebra.IsAlgebraic ℚ k] in
/-- `Sources.read` on the joint graph with the middle systems. -/
theorem readWith (hr : (S.withDesks H (ι ⊕ μ)).Translated H.emb n r) (g : k ≃+* k)
    (δ : D.1.A →+* B.ring) (hd : H.spec.comp E.ψ = δ) (marks : B.Fibre → D.1.Mark)
    (hm : ∀ u, D.1.eval (marks u) = H.emb.comp (u.toRingHom.comp δ))
    (fix : A.FixedWith E Fm Y R g) (φ : ℂ ≃+* ℂ)
    (hφ : φ.toRingHom.comp H.emb = H.emb.comp g.toRingHom) :
    A.ReadsWith E Fm Y R g marks φ :=
  fun t => E.from_fixed (A.a t) Y (A.atSourceWith E Fm Y R t)
    (SeedInput.focus_translated (.inl t) hr) g δ hd marks hm (fix t) φ hφ

/-- **The joint graph with the middle systems** (`Sources.exists_joint`). Choose it before the
change of place, and use one extension of that change on every original factor. -/
theorem exists_jointWith (hi : IsUnit ((B.chart.y n).val - 1)) (hB : Nonempty B.Fibre)
    (δ : D.1.A →+* B.ring) (hd : H.spec.comp E.ψ = δ) (marks : B.Fibre → D.1.Mark)
    (hm : ∀ u, D.1.eval (marks u) = H.emb.comp (u.toRingHom.comp δ)) :
    ∃ r : (S.withDesks H (ι ⊕ μ)).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb,
      (S.withDesks H (ι ⊕ μ)).Translated H.emb n r ∧
      ∃ (R : (A.systemsWith E Fm Y).Realization r) (C : ArcChart l (fun g : e.Y => g.val)),
        (∀ (base : StageAt e → FI) (budget : StageAt e → ℕ)
            (energy bound extra : StageAt e → ℝ),
          Prefix (PrefixChart (S.withDesks H (ι ⊕ μ)) H.emb n (A.systemsWith E Fm Y)
            r C base budget energy bound extra)) ∧
        ∀ g : k ≃+* k, A.FixedWith E Fm Y R g →
        ∃ φ : ℂ ≃+* ℂ, φ.toRingHom.comp H.emb = H.emb.comp g.toRingHom ∧
          A.ReadsWith E Fm Y R g marks φ := by
  obtain ⟨r, hr, ⟨R⟩⟩ := (A.systemsWith E Fm Y).exists_translated_realized n hi hB
  obtain ⟨C⟩ := ArcChart.exists_at_origin (l := l) e.gen
  refine ⟨r, hr, R, C, ?_, fun g fix => ?_⟩
  · exact prefix_chart (S.withDesks H (ι ⊕ μ)) H.emb n (A.systemsWith E Fm Y) r C hr ⟨R⟩
  obtain ⟨φ, hφ, _⟩ := LiftPairing.paired_root_returns H.emb (H.emb.comp g.toRingHom)
  exact ⟨φ, hφ, A.readWith E Fm Y R hr g δ hd marks hm fix φ hφ⟩

private abbrev slotWith (S : SeedInput B ε) (H : Horizontal B) (t : ι) :
    (S.withDesks H (ι ⊕ μ)).Seed := Sum.inl (Sum.inl t)

private abbrev verticesWith (I : SeedInput B ε) (i : I.Seed) :=
  Routes.Vertex (I.E i) (I.A i) (I.depth i)

omit [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- `Sources.reading` on the joint graph with the middle systems: the tickets of an
original factor come from the same two joint markings as its registered readings. -/
theorem readingWith [Fintype (S.withDesks H (ι ⊕ μ)).Seed]
    [DecidableEq (S.withDesks H (ι ⊕ μ)).Seed]
    [∀ i, Fintype (verticesWith (S.withDesks H (ι ⊕ μ)) i)]
    [∀ i, DecidableEq (verticesWith (S.withDesks H (ι ⊕ μ)) i)]
    (hr : (S.withDesks H (ι ⊕ μ)).Translated H.emb n r) {g : k ≃+* k}
    {marks : B.Fibre → D.1.Mark} {φ : ℂ ≃+* ℂ} (h : A.ReadsWith E Fm Y R g marks φ) (t : ι)
    (u : Sol r.P.zeroPoint N₁) (s₁ s₂ : N₁ →+* N₁)
    (levels : (S.withDesks H (ι ⊕ μ)).Seed → ℕ) (order : ℕ+)
    (he : ∀ i, Nat.card (GL (R.frames i).I (ZMod (2 ^ levels i))) ∣ order.val) :
    let chart := (r.P.fromSpread B.ring).comp (R.lines.line (slotWith (μ := μ) S H t)).M.A.incl
    s₁.comp chart = chart → s₂.comp chart = chart →
    let m₀ := marks (r.P.fibreEquiv B.ring u)
    ∃ (via : φ.toRingHom.comp (D.1.eval m₀) = D.1.eval m₀)
      (p₀ : EmbeddingReturn (R.lines.line (slotWith (μ := μ) S H t)).cage.W),
      p₀.φ = φ.toRingHom ∧
      E.ReadsReturn (A.a t) Y (A.atSourceWith E Fm Y R t) p₀ ⟨m₀, m₀, φ.toRingHom, via⟩ ∧
      SeedLines.AtOrder.Available R.lines R.frames levels order he
        ⟨slotWith (μ := μ) S H t, Sum.inl ()⟩
        (H.emb.comp (u.toRingHom.comp s₁))
        ((H.emb.comp g.toRingHom).comp (u.toRingHom.comp s₂)) p₀ := by
  intro chart h₁ h₂ m₀
  obtain ⟨via, p₀, hp, read, hx, hwx, hy, hwy⟩ := h t u s₁ s₂ h₁ h₂
  have ho := (E.marked (A.a t)).ordinary Y (A.atSourceWith E Fm Y R t)
    (SeedInput.focus_translated (.inl t) hr) (Sum.inl ())
  exact ⟨via, p₀, hp, read, SeedLines.AtOrder.available R.lines R.frames levels order he
    ⟨slotWith (μ := μ) S H t, Sum.inl ()⟩ _ _ p₀ ho hx hwx hy hwy⟩

end Horizontal.Sources
end
end SectionConjecture.LogBound.TorusSelection.Coverage
