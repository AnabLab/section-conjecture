import SectionConjecture.LogBound.TorusSelection.HorizontalFrames

/-!
# Indexed horizontal factors of one seed realization

Give each horizontal system its own ordinary vertex before choosing the joint
cover. The auxiliary line is common and each factor keeps its own frame torsor.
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

open LevelTorsors

namespace SeedInput

variable (S : SeedInput B ε) (H : Horizontal B)

/-- Extend the input by one copy of the ordinary line per horizontal system. -/
def withDesks (ι : Type) [Finite ι] : SeedInput B ε where
  Seed := ι ⊕ S.Seed
  E := fun | .inl _ => Unit | .inr t => S.E t
  A := fun | .inl _ => Empty | .inr t => S.A t
  Qh := fun | .inl _ => ↥H.line.holes | .inr t => S.Qh t
  finE := fun | .inl _ => inferInstanceAs (Finite Unit) | .inr t => S.finE t
  finA := fun | .inl _ => inferInstanceAs (Finite Empty) | .inr t => S.finA t
  finQ := fun | .inl _ => inferInstanceAs (Finite ↥H.line.holes) | .inr t => S.finQ t
  routes := fun | .inl _ => H.routes | .inr t => S.routes t
  depth := fun | .inl _ => 0 | .inr t => S.depth t
  boxes := fun | .inl _ => H.boxes ε | .inr t => S.boxes t
  line := fun | .inl _ => H.line | .inr t => S.line t
  cusp := fun | .inl _ => H.cusp | .inr t => S.cusp t
  w₀ := fun | .inl _ => fun _ => H.line.aux | .inr t => S.w₀ t
  clear := fun | .inl _ => H.clear ε | .inr t => S.clear t
  fixed := fun | .inl _ => H.fixed ε | .inr t => S.fixed t
  T := fun | .inl _ => H.T | .inr t => S.T t
  ring := fun | .inl _ => H.ring | .inr t => S.ring t
  domain := fun | .inl _ => H.domain | .inr t => S.domain t
  lift := fun | .inl _ => H.lift | .inr t => S.lift t
  spec := fun | .inl _ => H.spec | .inr t => S.spec t
  etale := fun | .inl _ => H.etale | .inr t => S.etale t
  spec_lift := fun | .inl _ => H.spec_lift | .inr t => S.spec_lift t
  Q := fun | .inl _ => H.Q | .inr t => S.Q t
  c₀ := fun | .inl _ => H.c₀ | .inr t => S.c₀ t
  hole := fun | .inl _ => H.puncture | .inr t => S.hole t
  central := fun | .inl _ => H.central | .inr t => S.central t
  cusp_eq := fun | .inl _ => rfl | .inr t => S.cusp_eq t

end SeedInput

namespace Horizontal.Desk

variable {ι : Type} [Finite ι] {H : Horizontal B} (P : ι → H.Desk)
  {S : SeedInput B ε} (Y : SeedSystems S H.emb)

/-- Give the horizontal copies their specified systems before translation. -/
def adjoinAll : SeedSystems (S.withDesks H ι) H.emb where
  J₀ := fun | .inl i => (P i).D | .inr t => Y.J₀ t
  C₀ := fun | .inl i => (P i).C | .inr t => Y.C₀ t
  frames := fun | .inl i => (P i).F.pull (P i).h | .inr t => Y.frames t
  ψ := fun | .inl i => (P i).ψ | .inr t => Y.ψ t
  line_eq := fun | .inl i => (P i).line_eq | .inr t => Y.line_eq t
  aux_eq := fun | .inl _ => rfl | .inr t => Y.aux_eq t
  const := fun | .inl i => (P i).const | .inr t => Y.const t

end Horizontal.Desk

variable {ι : Type} [Finite ι] {H : Horizontal B}
  {S : SeedInput B ε}

namespace SeedInput

/-- Read just one horizontal copy and all the original seeds. The pullback and
every retained vertex are inherited from the joint cover. -/
def focus (i : ι)
    (r : (S.withDesks H ι).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb) :
    (S.addHorizontal H).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb where
  P := r.P
  presentation := r.presentation
  w := fun | ⟨none, j⟩ => (r.atSeed (.inl i)).w j | ⟨some t, j⟩ => (r.atSeed (.inr t)).w j
  endpoint := by
    rintro x ⟨(_|t), j⟩
    · exact (r.atSeed (.inl i)).endpoint x j
    · exact (r.atSeed (.inr t)).endpoint x j
  interior := by
    rintro x ⟨(_|t), j⟩
    · exact (r.atSeed (.inl i)).interior x j
    · exact (r.atSeed (.inr t)).interior x j
  edge := by
    rintro ⟨(_|t), j⟩
    · exact (r.atSeed (.inl i)).edge j
    · exact (r.atSeed (.inr t)).edge j
  puncture := by
    rintro ⟨(_|t), j⟩
    · exact (r.atSeed (.inl i)).puncture j
    · exact (r.atSeed (.inr t)).puncture j

omit [Algebra.IsAlgebraic ℚ k] in
theorem focus_translated (i : ι)
    {r : (S.withDesks H ι).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
    {n : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim)}
    (hr : (S.withDesks H ι).Translated H.emb n r) :
    (S.addHorizontal H).Translated H.emb n (focus i r) := by
  obtain ⟨δ, hδ, hf⟩ := hr.2.2.1
  refine ⟨?_, ?_, ⟨δ, hδ, ?_⟩, hr.2.2.2⟩
  · rintro (_|t)
    · exact hr.1 (.inl i)
    · exact hr.1 (.inr t)
  · rintro (_|t)
    · exact hr.2.1 (.inl i)
    · exact hr.2.1 (.inr t)
  · rintro (_|t)
    · exact hf (.inl i)
    · exact hf (.inr t)

end SeedInput

namespace Horizontal.Desk

variable (P : ι → H.Desk) (Y : SeedSystems S H.emb)
    {r : (S.withDesks H ι).joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb}
    (R : (adjoinAll P Y).Realization r) (i : ι)

/-- Project the realization without choosing any new lines or passes. -/
def focus : ((P i).adjoin Y).Realization (SeedInput.focus i r) where
  line := fun | none => R.line (.inl i) | some t => R.line (.inr t)
  base := fun | none => R.base (.inl i) | some t => R.base (.inr t)
  base_eq := fun | none => R.base_eq (.inl i) | some t => R.base_eq (.inr t)
  cage_eq := fun | none => R.cage_eq (.inl i) | some t => R.cage_eq (.inr t)
  pass := fun | none => R.pass (.inl i) | some t => R.pass (.inr t)
  pass_base := fun | none => R.pass_base (.inl i) | some t => R.pass_base (.inr t)
  pass_w := fun | none => R.pass_w (.inl i) | some t => R.pass_w (.inr t)

omit [Algebra.IsAlgebraic ℚ k] in
theorem focus_frames : (focus P Y R i).frames none = R.frames (.inl i) := rfl

omit [Algebra.IsAlgebraic ℚ k] in
theorem focus_old (t : S.Seed) : (focus P Y R i).frames (some t) = R.frames (.inr t) := rfl

end Horizontal.Desk
end
end SectionConjecture.LogBound.TorusSelection.Coverage
