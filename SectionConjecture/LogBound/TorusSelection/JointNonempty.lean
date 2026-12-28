import SectionConjecture.LogBound.TorusSelection.JointDesks

/-!
# Nonempty data of the joint seed input

`Horizontal.Sources.on_spread` returns the seed spread at chosen depths and
boxes, extended by the horizontal copies, with one translated cover. The
certificates of `gate_lists` read this input at an endpoint of every seed, at
one seed, at one lift of the origin and under one embedding of the coefficients
into the algebraic numbers. These exist for any depths, boxes and translated
cover, the seed as soon as there is one horizontal copy or one seed of the
spread:

* a spread seed has its base point (`none`) as an endpoint, and a horizontal
  copy its ordinary vertex;
* one horizontal copy, or one seed of the spread, is a seed of the joint input;
* the lifts of the origin to the translated cover are the points of the fibre of
  the centre (`fibreEquiv`), which `on_spread` assumes nonempty;
* `k` is algebraic over `ℚ`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open TorusLevels OAI.NumberTheory.Transcendence.Groups JointPlan.Centres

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

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- Every seed of the joint input has an endpoint: the base point of a spread
seed, or the ordinary vertex of a horizontal copy. -/
theorem SeedSpread.nonempty_ends {σ : k →+* ℂ} (seeds : SeedSpread B σ)
    (depth : seeds.Seed → ℕ)
    (boxes : ∀ t, PathBoxes (seeds.routes t).path (seeds.routes t).patches ε (depth t + 2))
    (H : Horizontal B) (ι : Type) [Finite ι] :
    ∀ t, Nonempty (((seeds.input depth boxes).withDesks H ι).E t) := by
  rintro (_ | _)
  · exact ⟨()⟩
  · exact ⟨none⟩

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- One horizontal copy is a seed of the joint input. -/
theorem SeedInput.nonempty_withDesks_of_copy (S : SeedInput B ε) (H : Horizontal B) (ι : Type)
    [Finite ι] [Nonempty ι] : Nonempty (S.withDesks H ι).Seed :=
  inferInstanceAs (Nonempty (ι ⊕ S.Seed))

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] in
/-- One original seed is a seed of the joint input. -/
theorem SeedInput.nonempty_withDesks_of_seed (S : SeedInput B ε) (H : Horizontal B) (ι : Type)
    [Finite ι] [Nonempty S.Seed] : Nonempty (S.withDesks H ι).Seed :=
  inferInstanceAs (Nonempty (ι ⊕ S.Seed))

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The origin lifts to the translated cover as soon as the centre has a point
in its fibre. -/
theorem SeedInput.nonempty_lift (S : SeedInput B ε) {σ : k →+* ℂ}
    (r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ) (hB : Nonempty B.Fibre) :
    Nonempty (Sol r.P.zeroPoint (r.P.Cover B.ring)) :=
  hB.map (r.P.fibreEquiv B.ring).symm

omit [IsAlgClosed k] in
/-- The coefficients embed into the algebraic numbers. -/
theorem nonempty_coefficients : Nonempty (k →+* qbar) :=
  ⟨(IsAlgClosed.lift (R := ℚ) (S := k) (M := qbar)).toRingHom⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage
