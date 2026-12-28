import SectionConjecture.LogBound.TorusSelection.DeskPlacement
import SectionConjecture.LogBound.TorusSelection.IndexedDesks
import SectionConjecture.LogBound.TorusSelection.PrefixCharts
import SectionConjecture.LogBound.TorusSelection.SeedSource

/-!
# Horizontal systems on one marked graph

Trmark 189–211 and 372–379. Extend the seed input by the whole finite
family before translation. The level torsors used for the desk comparisons
are literally those of this one realization, including on unused factors.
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
open SeedEstimates.CircleSeed.GeometricTree.Ordinary

attribute [local instance] Clarity.holds

namespace Horizontal

variable [Tangent.Current] {K₀ : IntermediateField ℚ ℂ} {P : MarkedSystems.Desk K₀ → Prop}
  {ok : Inputs P} {D : Subtype P} {ι : Type} [Finite ι]

/-- A finite family of horizontal systems. The ranks, plans and integral
markings can all depend on the index. -/
structure Sources (ok : Inputs P) (D : Subtype P) (ι : Type) where
  h : ι → ℕ
  d : ι → ℕ
  r₀ : ι → ℕ
  s : ι → LivePlan ok D
  Z : ∀ t, Panel 2 D.1 (PeriodFlags.Ix (h t) (d t) (r₀ t))
  F : ∀ t, ModuleFlag K₀ (PeriodFlags.Ix (h t) (d t) (r₀ t))
  plan : ∀ t, CentralPlan ok D (Z t) (F t) (s t)
  a : ∀ t, (plan t).ArithmeticMarking

namespace Sources

variable (A : Sources ok D ι) {H : Horizontal B} (E : H.Placement D.1)
  {S : SeedInput B ε} (Y : SeedSystems S H.emb)

/-- Install all original lattices using the same placement. -/
def systems : SeedSystems (S.withDesks H ι) H.emb :=
  Desk.adjoinAll (fun t => E.marked (A.a t)) Y

variable {r : (S.withDesks H ι).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
    (R : (A.systems E Y).Realization r)

/-- The single-system comparison uses the actual factor of the joint graph. -/
def atSource (t : ι) : ((E.marked (A.a t)).adjoin Y).Realization (SeedInput.focus t r) :=
  Desk.focus (fun i => E.marked (A.a i)) Y R t

omit [Algebra.IsAlgebraic ℚ k] in
theorem input_level (t : ι) (j : ℕ) :
    (E.pair (A.a t) Y (A.atSource E Y R t) j).U = (R.frames (.inl t)).level j := rfl

local notation "N₁" => r.P.Cover B.ring

/-- Keep the change of algebraic place fixed on the original base values
of every horizontal copy. -/
def Fixed (g : k ≃+* k) : Prop :=
  ∀ (t : ι) (u : Sol r.P.zeroPoint N₁),
    g.toRingHom.comp (u.toRingHom.comp (R.lines.coverBase (.inl t))) =
      u.toRingHom.comp (R.lines.coverBase (.inl t))

/-- Both prescribed docks and all ticket readings, on each horizontal
factor of the same realized cover. -/
def Reads (g : k ≃+* k) (marks : B.Fibre → D.1.Mark) (φ : ℂ ≃+* ℂ) : Prop :=
  ∀ t : ι, E.ReadsFixed (A.a t) Y (A.atSource E Y R t) g marks φ

variable {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}

omit [Algebra.IsAlgebraic ℚ k] in
theorem read (hr : (S.withDesks H ι).Translated H.emb n r) (g : k ≃+* k)
    (δ : D.1.A →+* B.ring) (hd : H.spec.comp E.ψ = δ) (marks : B.Fibre → D.1.Mark)
    (hm : ∀ u, D.1.eval (marks u) = H.emb.comp (u.toRingHom.comp δ))
    (fix : A.Fixed E Y R g) (φ : ℂ ≃+* ℂ)
    (hφ : φ.toRingHom.comp H.emb = H.emb.comp g.toRingHom) :
    A.Reads E Y R g marks φ :=
  fun t => E.from_fixed (A.a t) Y (A.atSource E Y R t) (SeedInput.focus_translated t hr)
    g δ hd marks hm (fix t) φ hφ

/-- Choose the joint graph before the change of place, and use one
extension of that change on every factor. -/
theorem exists_joint (hi : IsUnit ((B.chart.y n).val - 1)) (hB : Nonempty B.Fibre)
    (δ : D.1.A →+* B.ring) (hd : H.spec.comp E.ψ = δ) (marks : B.Fibre → D.1.Mark)
    (hm : ∀ u, D.1.eval (marks u) = H.emb.comp (u.toRingHom.comp δ)) :
    ∃ r : (S.withDesks H ι).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb,
      (S.withDesks H ι).Translated H.emb n r ∧
      ∃ (R : (A.systems E Y).Realization r) (C : ArcChart l (fun g : e.Y => g.val)),
        (∀ (base : StageAt e → FI) (budget : StageAt e → ℕ)
            (energy bound extra : StageAt e → ℝ),
          Prefix (PrefixChart (S.withDesks H ι) H.emb n (A.systems E Y)
            r C base budget energy bound extra)) ∧
        ∀ g : k ≃+* k, A.Fixed E Y R g →
        ∃ φ : ℂ ≃+* ℂ, φ.toRingHom.comp H.emb = H.emb.comp g.toRingHom ∧
          A.Reads E Y R g marks φ := by
  obtain ⟨r, hr, ⟨R⟩⟩ := (A.systems E Y).exists_translated_realized n hi hB
  obtain ⟨C⟩ := ArcChart.exists_at_origin (l := l) e.gen
  refine ⟨r, hr, R, C, ?_, fun g fix => ?_⟩
  · exact prefix_chart (S.withDesks H ι) H.emb n (A.systems E Y) r C hr ⟨R⟩
  obtain ⟨φ, hφ, _⟩ := LiftPairing.paired_root_returns H.emb (H.emb.comp g.toRingHom)
  exact ⟨φ, hφ, A.read E Y R hr g δ hd marks hm fix φ hφ⟩

/-- Use the actual seed spread and the point equations from
`SeedBase.DeskMarked`. The marks are fixed before the subdivision,
translation and choice of the realization. -/
theorem on_spread {σ : k →+* ℂ} (seeds : SeedSpread B σ)
    (hi : IsUnit ((B.chart.y n).val - 1)) (hB : Nonempty B.Fibre) (hε : 0 < ε)
    (δ : D.1.A →+* B.ring) (marks : B.Fibre → D.1.Mark)
    (hm : ∀ u, D.1.eval (marks u) = σ.comp (u.toRingHom.comp δ)) :
    let line := atDesk σ D.1 δ
    let place := placement (J := D.1) δ hB.some (D.1.loc (marks hB.some)) (hm _)
    ∃ (depth : seeds.Seed → ℕ)
      (boxes : ∀ t, PathBoxes (seeds.routes t).path (seeds.routes t).patches ε (depth t + 2)),
      let input := (seeds.input depth boxes).withDesks line ι
      let baseSystems := seeds.systems depth boxes
      let allSystems := A.systems place baseSystems
      ∃ r : input.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ,
        input.Translated σ n r ∧
        ∃ (R : allSystems.Realization r) (C : ArcChart l (fun g : e.Y => g.val)),
          (∀ (base : StageAt e → FI) (budget : StageAt e → ℕ)
              (energy bound extra : StageAt e → ℝ),
            Prefix (PrefixChart input σ n allSystems r C base budget energy bound extra)) ∧
          ∀ g : k ≃+* k, A.Fixed place baseSystems R g →
            ∃ φ : ℂ ≃+* ℂ, φ.toRingHom.comp σ = σ.comp g.toRingHom ∧
              A.Reads place baseSystems R g marks φ := by
  intro line place
  obtain ⟨depth, ⟨boxes⟩⟩ := seeds.exists_boxes hε
  exact ⟨depth, boxes, A.exists_joint place (seeds.systems depth boxes) hi hB δ
    (placement_spec (J := D.1) δ hB.some (D.1.loc (marks hB.some)) (hm _)) marks hm⟩

end Sources
end Horizontal
end
end SectionConjecture.LogBound.TorusSelection.Coverage
