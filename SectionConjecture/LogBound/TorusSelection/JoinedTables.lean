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

/-- Store the specialization map, cusp and ordered centres with the hall, its punctured
line and the chosen levels. Equality of records transports the
punctures and the ring operations together with every coordinate. -/
abbrev LineRecord (V R : Type) [CommRing R] :=
  Σ J : Hall, Σ C : Cage J, Σ _F : SeedFrames C.W, (J.A →+* R) × J.A × (V → J.A)

/-- The original table comparison needs only the marked line. The
hot comparison uses the specialization map of the full record. -/
def LineRecord.marked {V R : Type} [CommRing R] (r : LineRecord V R) :
    Σ J : Hall, Σ C : Cage J, Σ _F : SeedFrames C.W, J.A × (V → J.A) :=
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.2⟩

/-- Read the chart at an entire list of vertices in one operation. -/
def SeedSystems.Realization.record {S : SeedInput B ε} {σ : k →+* ℂ} {Y : SeedSystems S σ}
    {r : S.joint.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ} (R : Y.Realization r)
    (t : S.Seed) {V : Type} (v : V → Routes.Vertex (S.E t) (S.A t) (S.depth t)) :
    LineRecord V B.ring :=
  ⟨(R.line t).hall, (R.line t).cage, R.frames t, (R.line t).M.D.toSpread,
    (R.line t).M.cusp,
    fun j => (R.line t).M.centre (v j)⟩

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

/-- Record of the preliminary tour with its original chart. -/
def record {σ : k →+* ℂ} {S : SeedBase B σ} (A : S.Tables e)
    (t : S.Seed) {V : Type} (v : V → A.J t) : LineRecord V B.ring :=
  ⟨(A.line t).hall, (A.line t).cage, (S.frames t).pull (A.pass t),
    (A.line t).M.D.toSpread, (A.line t).M.cusp,
    fun j => A.coord t (v j)⟩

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

/-- Read each fixed function in its own copy of the joint graph.
Specialize the first clause of `Translated` at the doubly right
index. A fixed left vertex is outside the range of `Sum.inr`. -/
theorem retains (hr : (A.diagram (T := T) (ι := ι)).Translated H.emb i r)
    (t : S.Seed) (j : A.J t) :
    (r.atSeed (.inr (.inr t))).w (.inl j) = (A.tour t).w j := by
  refine hr.1 (.inr (.inr t)) (.inl j) ?_
  rintro ⟨u, hu⟩
  cases hu

/-- The original ledger and coordinate agreement, together with their
simultaneous form on any reindexing of the vertices. -/
def KeepsRecord (R : (A.allSystems P Y).Realization r) : Prop :=
  A.Keeps P Y r R ∧ ∀ t : S.Seed, ∀ {V : Type} (v : V → A.J t),
    R.record (.inr (.inr t)) (fun j : V => .inl (v j)) = A.record t v

set_option maxHeartbeats 400000 in
/-- At the `inr (inr t)` indices reuse the actual
line of `A.line t` with its lift of each old section, reindexed via
`Sum.inl` and the fixed-section clause of `hr`. The right branch of
a pinned vertex has an empty factor. Thus the chart and hall do not
change and the original pass still works. At every other index use
`SeedSystems.exists_line` and `exists_pass_of_eq_pull`. Keep the
prescribed pullback frames, since `TicketTable.Over` reads the full
sigma pair. -/
theorem realize_record (hr : (A.diagram (T := T) (ι := ι)).Translated H.emb i r)
    (present : Nonempty B.Fibre) :
    ∃ R : (A.allSystems P Y).Realization r, A.KeepsRecord P Y r R := by
  classical
  obtain ⟨R⟩ := (A.allSystems P Y).exists_realization r hr.2.1 present
  let L (t : S.Seed) : SeedLine (r.atSeed (.inr (.inr t))) (S.lift t) (S.spec t)
      (S.line t) (S.Q t) (S.lifted t) :=
    { M :=
        { A := (A.line t).M.A
          D := (A.line t).M.D
          line := (A.line t).M.line
          aux_eq := (A.line t).M.aux_eq
          holes_eq := (A.line t).M.holes_eq
          cusp := (A.line t).M.cusp
          cusp_eq := (A.line t).M.cusp_eq
          lift := fun j => Sum.elim (A.line t).M.lift (fun p => nomatch p.1) j
          lift_eq := by
            rintro (j | ⟨x, _⟩)
            · exact ((A.line t).M.lift_eq j).trans (A.retains i r hr t j).symm
            · exact nomatch x }
      fibre := present
      hole := S.hole t
      central := S.central t
      listed := by rw [S.cusp_eq]; exact hr.2.1 (.inr (.inr t)) }
  let R' : (A.allSystems P Y).Realization r :=
    { line := fun
        | .inl u => R.line (.inl u)
        | .inr (.inl u) => R.line (.inr (.inl u))
        | .inr (.inr t) => L t
      base := fun
        | .inl u => R.base (.inl u)
        | .inr (.inl u) => R.base (.inr (.inl u))
        | .inr (.inr t) => A.base t
      base_eq := fun
        | .inl u => R.base_eq (.inl u)
        | .inr (.inl u) => R.base_eq (.inr (.inl u))
        | .inr (.inr t) => A.base_eq t
      cage_eq := fun
        | .inl u => R.cage_eq (.inl u)
        | .inr (.inl u) => R.cage_eq (.inr (.inl u))
        | .inr (.inr t) => A.cage_eq t
      pass := fun
        | .inl u => R.pass (.inl u)
        | .inr (.inl u) => R.pass (.inr (.inl u))
        | .inr (.inr t) => A.pass t
      pass_base := fun
        | .inl u => R.pass_base (.inl u)
        | .inr (.inl u) => R.pass_base (.inr (.inl u))
        | .inr (.inr t) => A.pass_base t
      pass_w := fun
        | .inl u => R.pass_w (.inl u)
        | .inr (.inl u) => R.pass_w (.inr (.inl u))
        | .inr (.inr t) => A.pass_w t }
  have hc (t : S.Seed) (j : A.J t) : (L t).M.centre (.inl j) = (A.line t).M.centre j := by
    unfold LineModel.centre
    rw [A.retains i r hr t j]
    rfl
  refine ⟨R', ⟨fun t => ⟨rfl, fun j => heq_of_eq (hc t j)⟩, ?_⟩⟩
  intro t V v
  exact congrArg (fun coords : V → (A.line t).hall.A =>
    (⟨(A.line t).hall, (A.line t).cage, (S.frames t).pull (A.pass t),
      (A.line t).M.D.toSpread, (A.line t).M.cusp, coords⟩ : LineRecord V B.ring)) (funext fun j => hc t (v j))

/-- At the `inr (inr t)` indices reuse the actual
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
  obtain ⟨R, h⟩ := A.realize_record P Y i r hr present
  exact ⟨R, h.1⟩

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

/-- Keep all coordinates in the same chart on the translated cover. -/
theorem on_joint_record (hi : IsUnit ((B.chart.y i).val - 1)) (present : Nonempty B.Fibre) :
    ∃ r : (A.diagram (T := T) (ι := ι)).joint.OnCover l.sectionAtZero
        (fun g : e.Y => g.val) H.emb,
      (A.diagram (T := T) (ι := ι)).Translated H.emb i r ∧
      ∃ R : (A.allSystems P Y).Realization r, A.KeepsRecord P Y r R ∧
        ∀ t : S.Seed, (∀ j, (r.atSeed (.inr (.inr t))).w (.inl j) = (A.tour t).w j) ∧
          ∃ W : (A.D t).OnCover l.sectionAtZero (fun g : e.Y => g.val) H.emb,
            W.P = r.P ∧ W.w = (A.tour t).w := by
  obtain ⟨r, hr⟩ := (A.diagram (T := T) (ι := ι)).exists_translated H.emb i hi
  obtain ⟨R, keep⟩ := A.realize_record P Y i r hr present
  refine ⟨r, hr, R, keep, fun t => ⟨A.retains i r hr t, ?_⟩⟩
  exact (A.tour t).restore ε (r.atSeed (.inr (.inr t))).dropLine (A.retains i r hr t)

end SeedBase.Tables
end
end SectionConjecture.LogBound.TorusSelection.Coverage
