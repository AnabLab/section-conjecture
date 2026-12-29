import SectionConjecture.LogBound.TorusSelection.TableSeeds

/-!
# Joint realization retaining the complete ordered frames

Trmark 155–220. The two injections `inr ∘ inl` and `inr ∘ inr`
keep the slot and the ordered composite distinct. The first summand
is for the horizontal and middle systems. This choice is made once
for a fixed stage order, before translation to a local model.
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



/-- Read the pair before specializing the dependent index. -/
def SeedSystems.Realization.entry {S : SeedInput B ε} {σ : k →+* ℂ} {Y : SeedSystems S σ}
    {r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ} (R : Y.Realization r)
    (t : S.Seed) : Σ J, SeedFrames J := ⟨(R.line t).cage.W, R.frames t⟩

open Matrix

/-- Transport the all-seed divisibility directly through the frame
equality of a code. Use at the visible level of an occupied bin. -/
theorem SeedSystems.Realization.dvd_of_entry {S : SeedInput B ε} [Fintype S.Seed]
    {σ : k →+* ℂ} {Y : SeedSystems S σ}
    {r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ} (R : Y.Realization r)
    (t : S.Seed) {u : Σ J, SeedFrames J} (hu : u = R.entry t)
    {b₀ top : ℕ} (hb : b₀ ≤ top) :
    Nat.card (GL u.2.I (ZMod (2 ^ b₀))) ∣ (R.family.orderUpTo top).val := by
  subst u
  exact R.family.dvd_orderUpTo t hb

/-- The centre coordinate used by the chosen realization. -/
abbrev SeedSystems.Realization.coord {S : SeedInput B ε} {σ : k →+* ℂ} {Y : SeedSystems S σ}
    {r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ} (R : Y.Realization r)
    (t : S.Seed) := (R.line t).M.centre

namespace SeedBase.Tables

variable {H : Horizontal B} {ι : Type} [Finite ι] (P : ι → H.Desk)
    {S : SeedBase B H.emb} (A : S.Tables e) {T : SeedInput B ε}
    (Y : SeedSystems T H.emb)

abbrev diagram := (T.join (A.pinned ε)).withDesks H ι

abbrev allSystems := Horizontal.Desk.adjoinAll P (Y.join (A.systems ε))

variable (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (r : ((T.join (A.pinned ε)).withDesks H ι).joint.OnCover l.sectionAtZero
      (fun g : e.Y => g.val) H.emb)

/-- The whole ordered system at the index of its composite seed. -/
def Keeps (R : (A.allSystems P Y).Realization r) : Prop :=
  ∀ t : S.Seed,
    R.entry (.inr (.inr t)) = A.ledger t ∧
    ∀ j : A.J t, HEq (R.coord (.inr (.inr t)) (.inl j)) (A.coord t j)

/-- Reserved: worker-3. At the `inr (inr t)` indices reuse the actual
line of `A.line t` with its lift of each old section, reindexed via
`Sum.inl` and the fixed-section clause of `hr`. The right branch of
a pinned vertex has an empty factor. Thus the chart and hall do not
change and the original pass still works. At every other index use
`SeedSystems.exists_line` and `exists_pass_of_eq_pull`. Keep the
prescribed pullback frames, since `TicketTable.Over` reads the full
sigma pair. -/
theorem realize (hr : (A.diagram (T := T) (ι := ι)).Translated H.emb i r)
    (present : Nonempty B.Fibre) :
    ∃ R : (A.allSystems P Y).Realization r, A.Keeps P Y r R := by
  sorry

/-- Read each fixed function in its own copy of the joint graph.
Specialize the first clause of `Translated` at the doubly right
index. A fixed left vertex is outside the range of `Sum.inr`. -/
theorem retains (hr : (A.diagram (T := T) (ι := ι)).Translated H.emb i r)
    (t : S.Seed) (j : A.J t) :
    (r.atSeed (.inr (.inr t))).w (.inl j) = (A.tour t).w j := by
  sorry

/-- The levels and the original diagram of each composite are now on
the one pullback of all systems. Use `TowerStops.on_joint` with the
same fixed-vertex equalities to keep the order and the lifts. -/
theorem on_joint (hi : IsUnit ((B.chart.y i).val - 1)) (present : Nonempty B.Fibre) :
    ∃ r : (A.diagram (T := T) (ι := ι)).joint.OnCover l.sectionAtZero
        (fun g : e.Y => g.val) H.emb,
      (A.diagram (T := T) (ι := ι)).Translated H.emb i r ∧
      ∃ R : (A.allSystems P Y).Realization r, A.Keeps P Y r R ∧
        ∀ t : S.Seed, (∀ j, (r.atSeed (.inr (.inr t))).w (.inl j) = (A.tour t).w j) ∧
          ∃ W : (A.D t).OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb,
            W.P = r.P ∧ W.w = (A.tour t).w := by
  obtain ⟨r, hr⟩ := (A.diagram (T := T) (ι := ι)).exists_translated H.emb i hi
  obtain ⟨R, keep⟩ := A.realize P Y i r hr present
  refine ⟨r, hr, R, keep, fun t => ⟨A.retains i r hr t, ?_⟩⟩
  exact (A.tour t).restore ε (r.atSeed (.inr (.inr t))).dropLine (A.retains i r hr t)

end SeedBase.Tables
end
end SectionConjecture.LogBound.TorusSelection.Coverage
