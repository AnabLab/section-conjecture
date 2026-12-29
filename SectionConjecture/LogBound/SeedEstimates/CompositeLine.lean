import SectionConjecture.LogBound.SeedEstimates.NamedDesign
import SectionConjecture.LogBound.SeedEstimates.SystemNotes

/-!
# Both displays and the arithmetic columns on the prescribed tuple line

Trmark 155–220. One formula prescribes both lists of loops. Its
projection identities are used three times, for the marking at the
auxiliary section, for holomorphy on each fibre and for the spans.
The same marked block is then used at every embedding of the point.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems
open GeneratingLine Polynomial MarkedCharts.HallFrames

local instance compositeLineDigit : Digit := ⟨2, Nat.prime_two⟩

variable {J : Hall} {C : Cage J} {T : Type} [TopologicalSpace T]
    {P : MarkedLines T} {π : T → J.Pt} (a : Placement C P (fun t => (π t).toRingHom))
    {O : VariationTuple} {F : Type} [Field F] [Algebra F ℂ]
    {c : TupleIndex O → F} {K : Set (TupleIndex O → ℂ)}
    {Q : Formula c (tupleJet O F)} {b : TupleIndex O → J.A} {f : ∀ j, Pass C.W (O.U j)}

structure TupleLine (C : Cage J) (Q : Formula c (tupleJet O F))
    (b : TupleIndex O → J.A) (f : ∀ j, Pass C.W (O.U j)) : Prop where
  centre : algebraMap F ℂ ∘ c = tupleCenter O
  aux : C.aux = 1
  coords (s : C.W.Pt) (j : O.J) :
    (O.B j).open.coord ((f j).pt s) =
      Q.atPoint (C.baseHom.pt s ∘ b) (s C.w) ∘ Sigma.mk j
  den (s : C.W.Pt) : aeval (s C.w) Q.D ≠ 0

namespace TupleLine

variable (L : TupleLine C Q b f)
include L

theorem section_point (s : C.W.Mark)
    (h : C.W.loc s = C.originHom.pt (C.baseHom.pt (C.W.loc s))) :
    O.Same O.cp (projected O f s) := by
  have one : C.W.loc s C.w = 1 := by
    have e : C.W.loc s C.w = C.baseHom.pt (C.W.loc s) (C.retraction C.w) :=
      congrArg (fun x => x C.w) h
    rw [e, C.retraction_w, L.aux, map_one]
  intro j
  have e : (O.U j).loc ((f j).lift s) = (O.U j).loc (O.cp j) := by
    rw [(f j).loc_lift]
    apply (O.B j).open.injective_coord
    rw [L.coords, one, Q.atPoint_one, L.centre]
    rfl
  exact congrArg Sol.toRingHom e.symm

theorem landing (x : P.Y) (hx : x ∈ P.landing) :
    O.Same O.cp (compositeMark O (placed a) f x) :=
  L.section_point _ (composite_landing a x hx)

theorem analytic (j : O.J) : Diagonal.OnFibres (B := O.B j) (placed a) (f j) := by
  intro t
  refine ⟨fun w i => Q.atPoint (π t ∘ b) w ⟨j,i⟩, fun z hz => ?_⟩
  subst t
  let s := (placed a).base z
  have avoid : ∀ i ∈ C.holes, z.val.2 ≠ π z.val.1 i :=
    fun i hi => (a.mem _ _).mp z.property ⟨i, hi⟩
  have base : C.baseHom.pt s = π z.val.1 := C.ptBase _ _ avoid
  have val : s C.w = z.val.2 := C.ptW _ _ avoid
  refine ⟨?_, fun i => Q.analytic_coord _ ⟨j,i⟩ ?_⟩
  · change (O.B j).open.coord ((f j).pt s) = _
    rw [L.coords, base, val]
    rfl
  · rw [← val]
    exact L.den s

variable {I : Type} [Fintype I] [DecidableEq I] {V : TensorPresentation O I}
    {d : ℕ} (p : ColumnLoops V d) (q : ColumnLoops V.dual d)

theorem both_loops {δ : ℝ}
    (clear : ∀ j, ClearLoops (O.B j) (fun i => Sum.elim p.path q.path i j) δ)
    (shadow : Shadows Q K (tupleLoops L.centre (Sum.elim p.path q.path)) δ)
    (r : J.Pt) (hr : (r ∘ b) ∈ K)
    (inside : ∀ w : ℂ, w ≠ 0 → aeval w Q.D ≠ 0 →
      (∀ j, Q.atPoint (r ∘ b) w ∘ Sigma.mk j ∈ (O.B j).open.good) →
      ∀ i ∈ C.holes, w ≠ r i) :
    Realizes (placed a) f p.path ∧ Realizes (placed a) f q.path := by
  have h := tuple_loops_on_chart L.centre (Sum.elim p.path q.path) a b f L.aux
    L.coords clear shadow r hr inside
  constructor <;> intro x hx <;> obtain ⟨ef, hit⟩ := h x hx
  · exact ⟨ef, fun i => hit (.inl i)⟩
  · exact ⟨ef, fun i => hit (.inr i)⟩

/-- Fix the generator names before constructing paths at individual
reference lifts and before reading the arithmetic notes. -/
theorem marked_named (front : Realizes (placed a) f p.path) (back : Realizes (placed a) f q.path)
    (anti : ∀ x, IteratedPeriods.Antipodal V.B 0 (V.F x))
    {N : ℕ} (hN : V.B.L ≤ N) :
    ∃ (B : MarkedBlock P I) (name : I → B.gen.Name),
      (∀ [Nonempty I], P.Punctured → ∀ x : P.Y,
        ∃ u : PathDesign B.gen x, u.name = name ∧ u.mat.det.natAbs = p.M.det.natAbs) ∧
      (∀ x z h, B.change x z h = V.shift (compositeMark_same (placed a) f x z h)) ∧
      (compositeChart V B (compositeMark O (placed a) f)).Plays N ∧
      ∀ (tower : ArithmeticSystem.TorsorFrame (composite_integral V f))
        (cusp : C.cusp) (large : C.large) (β : J.A →+* qbar),
      ∃ notes : (a.block tower B cusp large).Notes, ∀ (σ : qbar →+* ℂ) (t : T),
        (π t).toRingHom = σ.comp β →
        (a.block tower B cusp large).MatchesFrame notes β σ t (a.frames tower B cusp large) := by
  let B := tensorBlock V (placed a) f (L.landing a) p q front back
  refine ⟨B, id, ?_, fun _ _ _ => rfl, ?_, ?_⟩
  · intro _ hp x
    exact named_design V (placed a) f (L.landing a) p front hp x
  · refine compositeMark_plays V B (placed a) f (fun _ _ _ => rfl) (fun _ => anti _)
      (L.analytic a) ?_ hN
    exact compositeChart_tones V B _ (L.landing a) p.v q.v p.fixed q.fixed
      (tensor_note V (placed a) f (L.landing a) p.v)
      (tensor_note V.dual (placed a) f (L.landing a) q.v)
  · intro tower cusp large β
    exact composite_notes V f (composite_proj V f) tower a B p.v p.fixed L.section_point
      (fun i x hx _ => tensor_note V (placed a) f (L.landing a) p.v i x hx) cusp large β

/-- Forget the named paths when only the marked block is needed. -/
theorem marked (front : Realizes (placed a) f p.path) (back : Realizes (placed a) f q.path)
    (anti : ∀ x, IteratedPeriods.Antipodal V.B 0 (V.F x))
    {N : ℕ} (hN : V.B.L ≤ N) :
    ∃ B : MarkedBlock P I,
      (∀ x z h, B.change x z h = V.shift (compositeMark_same (placed a) f x z h)) ∧
      (compositeChart V B (compositeMark O (placed a) f)).Plays N ∧
      ∀ (tower : ArithmeticSystem.TorsorFrame (composite_integral V f))
        (cusp : C.cusp) (large : C.large) (β : J.A →+* qbar),
      ∃ notes : (a.block tower B cusp large).Notes, ∀ (σ : qbar →+* ℂ) (t : T),
        (π t).toRingHom = σ.comp β →
        (a.block tower B cusp large).MatchesFrame notes β σ t (a.frames tower B cusp large) := by
  obtain ⟨B, _, _, h⟩ := L.marked_named a p q front back anti hN
  exact ⟨B, h⟩

end TupleLine
end SectionConjecture.LogBound.SeedEstimates.RootedSweep
