import SectionConjecture.LogBound.TraceCharts.DeskConstants
import SectionConjecture.LogBound.TorusSelection.Prescribed

/-!
# The ordinary horizontal factor of the seed graph

Trmark 189–211 and 372–379. Use the polynomial chart, the constant lift
of the desk map and the ordinary vertex at one. The system on this line
is pulled from the original desk. There are no edges or cusp tickets on
this extra factor.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres
open TraceCharts MarkedCharts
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
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

attribute [local instance] Clarity.holds

namespace Horizontal

open scoped Classical in
/-- A punctured line with the zero section deleted and the vertex at one. -/
def deskLine (J : Hall) : Cage J where
  holes := {0}
  aux := 1
  sep := by simp
  clear := by simp

/-- Keep the desk evaluation constant in the horizontal variable. -/
def atDesk (σ : k →+* ℂ) (J : Hall) (δ : J.A →+* B.ring) : Horizontal B where
  emb := σ
  T := B.ring[X]
  domain := by
    let := B.M.domain
    infer_instance
  lift := RingHom.id _
  spec := Polynomial.evalRingHom 0
  etale := RingHom.Etale.of_bijective Function.bijective_id
  spec_lift := RingHom.comp_id _
  Q := (deskLine J).map (Polynomial.C.comp δ)
  c₀ := 0
  puncture := (deskLine J).map_cusp (Polynomial.C.comp δ) (by simp [PuncturedLineData.cusp, deskLine])

variable {σ : k →+* ℂ} {J : Hall} (δ : J.A →+* B.ring)

/-- The placement on the same desk from its evaluation at a single lift. -/
def placement (u : B.Fibre) (m : J.Pt) (hm : m.toRingHom = σ.comp (u.toRingHom.comp δ)) :
    (atDesk σ J δ).Placement J where
  C := deskLine J
  ψ := Polynomial.C.comp δ
  line_eq := rfl
  const x := by
    obtain ⟨a, ha, hδ⟩ := desk_constants J δ σ u m hm x
    exact ⟨a, ha, congrArg Polynomial.C hδ⟩

omit [Algebra.IsAlgebraic ℚ k] in
/-- Specialization is the prescribed map on all desk functions. -/
theorem placement_spec (u : B.Fibre) (m : J.Pt)
    (hm : m.toRingHom = σ.comp (u.toRingHom.comp δ)) :
    (atDesk σ J δ).spec.comp (placement δ u m hm).ψ = δ :=
  RingHom.ext fun _ => Polynomial.eval_C

end Horizontal

namespace Horizontal.Placement

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
    {ok : Inputs P} {D : Subtype P} {s : LivePlan ok D} {h d r₀ : ℕ}
    {Z : Panel 2 D.1 (PeriodFlags.Ix h d r₀)} {F : ModuleFlag K₀ (PeriodFlags.Ix h d r₀)}
    {plan : CentralPlan ok D Z F s} (a : plan.ArithmeticMarking)
    {H : Horizontal B} (E : H.Placement D.1)

variable {S : SeedInput B ε} (Y : SeedSystems S H.emb)
    {r : (S.addHorizontal H).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
    (R : ((E.marked a).adjoin Y).Realization r)

private abbrev added (S : SeedInput B ε) (H : Horizontal B) :
    (S.addHorizontal H).Seed := none

local notation "extra" => added S H
local notation "N₁" => r.P.Cover B.ring
local instance : CommRing ((S.addHorizontal H).T extra) := H.ring
local instance : IsDomain ((S.addHorizontal H).T extra) := H.domain

set_option maxHeartbeats 400000 in
/-- At every lift use the one ordinary vertex with the given desk mark at both ends. -/
def ReadsFixed (g : k ≃+* k) (marks : B.Fibre → D.1.Mark) (φ : ℂ ≃+* ℂ) : Prop :=
  let chart := (r.P.fromSpread B.ring).comp (R.line extra).M.A.incl
  ∀ (u : Sol r.P.zeroPoint N₁) (s₁ s₂ : N₁ →+* N₁),
    s₁.comp chart = chart → s₂.comp chart = chart →
    let m₀ := marks (r.P.fibreEquiv B.ring u)
    E.ReadsGraph a Y R (H.emb.comp (u.toRingHom.comp s₁))
      ((H.emb.comp g.toRingHom).comp (u.toRingHom.comp s₂)) (Sum.inl ())
      φ.toRingHom m₀ m₀

omit [Algebra.IsAlgebraic ℚ k] in
set_option maxHeartbeats 400000 in
/-- Use the desk marks fixed by the ordinary construction and keep the
conjugation uniform in the lift and in both changes of the auxiliary cover.
The two invariance hypotheses are the point and chart clauses of the joint
field of definition. -/
theorem from_fixed {i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (hr : (S.addHorizontal H).Translated H.emb i r) (g : k ≃+* k)
    (δ : D.1.A →+* B.ring) (hd : H.spec.comp E.ψ = δ) (marks : B.Fibre → D.1.Mark)
    (hm : ∀ u, D.1.eval (marks u) = H.emb.comp (u.toRingHom.comp δ))
    (fix : ∀ u : Sol r.P.zeroPoint N₁,
      g.toRingHom.comp (u.toRingHom.comp ((R.line extra).coverBase)) =
        u.toRingHom.comp ((R.line extra).coverBase))
    (φ : ℂ ≃+* ℂ) (hφ : φ.toRingHom.comp H.emb = H.emb.comp g.toRingHom) :
    E.ReadsFixed a Y R g marks φ := by
  have all := E.of_conjugation a Y R hr g φ hφ
  unfold ReadsFixed
  intro chart u s₁ s₂ h₁ h₂ m₀
  exact all u u (fix u) s₁ s₂ h₁ h₂ (Sum.inl ()) m₀ m₀ δ hd (hm _) (hm _)


set_option maxHeartbeats 400000 in
/-- Choose the conjugation before the horizontal systems. Each system can
have its own plan, graph realization and seed family. The change of place
and the marks on the desk are shared. -/
theorem simultaneous (g : k ≃+* k)
    (δ : D.1.A →+* B.ring) (hd : H.spec.comp E.ψ = δ) (marks : B.Fibre → D.1.Mark)
    (hm : ∀ u, D.1.eval (marks u) = H.emb.comp (u.toRingHom.comp δ)) :
    ∃ φ : ℂ ≃+* ℂ, φ.toRingHom.comp H.emb = H.emb.comp g.toRingHom ∧
      ∀ {h d r₀ : ℕ} {Z : Panel 2 D.1 (PeriodFlags.Ix h d r₀)}
        {F : ModuleFlag K₀ (PeriodFlags.Ix h d r₀)} {plan : CentralPlan ok D Z F s}
        (a : plan.ArithmeticMarking) {ε : ℝ} {S : SeedInput B ε} (Y : SeedSystems S H.emb)
        {r : (S.addHorizontal H).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
        (R : ((E.marked a).adjoin Y).Realization r)
        {i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)},
        (S.addHorizontal H).Translated H.emb i r →
        (∀ u : Sol r.P.zeroPoint (r.P.Cover B.ring),
          g.toRingHom.comp (u.toRingHom.comp (R.line (added S H)).coverBase) =
            u.toRingHom.comp (R.line (added S H)).coverBase) →
        E.ReadsFixed a Y R g marks φ := by
  obtain ⟨φ, hφ, _⟩ := LiftPairing.paired_root_returns H.emb (H.emb.comp g.toRingHom)
  refine ⟨φ, hφ, ?_⟩
  intro h d r₀ Z F plan a ε S Y r R i hr fix
  exact E.from_fixed a Y R hr g δ hd marks hm fix φ hφ

end Horizontal.Placement
end
end SectionConjecture.LogBound.TorusSelection.Coverage
