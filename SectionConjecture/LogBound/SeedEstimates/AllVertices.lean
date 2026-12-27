import SectionConjecture.LogBound.SeedEstimates.OneVertex
import SectionConjecture.LogBound.SeedEstimates.ArrowOrder
import SectionConjecture.LogBound.SeedEstimates.ReadArrows

/-!
# The simultaneous readings and their vertex laws

The lift attached to each centre is fixed once for the entire plan.
Both readings of an intermediate vertex use its one prescribed tape.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration Nonstandard Grid Transport
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open OrdinaryTree
open NodeFrame
open scoped LaurentSeries

universe v

variable {R P : Type} [CommRing R] [Tangent.Current] {φ : P → R →+* ℂ}
    {m n : FI} {B : P → PointComparison m} {C : P → PointComparison n}
    {F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m}
    {G : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

/-- Each vertex has its prescribed ordered reading. This includes the
root and the original fuel occurrences needed by the measurement step. -/
def Plan.installs (d : Plan φ m B F) (l : d.Charts) (u : d.Curves) (W : Set P) : Prop :=
  ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} [Giant S.k] {s : Stage R P S}
    {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
    {X : ComparisonFamily S.diagram I} {A : ModuleFlag S.K⸨X⸩ I} {D : S.Pick → GL I (★ℝ)}
    (ev : Evaluation s.realizes d.tree X A D) {Ctr : Type v}
    (y : Ctr → ★P),
    (∀ β ∈ Set.Icc S.b₀ S.b₁, Huge (S.k ^ β)) → (∀ c, ☆(⬡(y c) ∈ W)) →
    List.Forall₂ s.sameArrow d.arrows (evaluatedArrows ev) →
    ∃ Φ : d.tree.VertexFrames S Ctr, (∀ pk, ev.VertexLaws pk Φ) ∧
      d.plays l u y X A D (Φ d.tree.top) ∧ d.atFuel l u y ev Φ

variable {W : Set P}

private theorem Plan.install_fuel (s₀ : Input R P) {l : (Plan.fuel (φ := φ) s₀).Charts}
    {u : (Plan.fuel (φ := φ) s₀).Curves} {g : Grading s₀.n}
    (h : (Plan.fuel (φ := φ) s₀).atVertex l g u W) :
    (Plan.fuel (φ := φ) s₀).installs.{v} l u W := by
  unfold Plan.installs
  eventually M =>
  intro _ _ _ _ S _ s I _ _ _ X A D ev Ctr y big hy arrows
  obtain ⟨Q, hQ, cost⟩ := ‡h.install ev y big hy
  cases ev with
  | fuel ν valid system index =>
    refine ⟨fun _ => Q, cost, hQ, ?_⟩
    intro r c z hz
    cases r
    exact hQ c z hz

set_option maxHeartbeats 400000 in
private theorem Plan.install_plus {a : Plan φ m B F} {b : Plan φ n C G}
    {l : a.Charts} {r : b.Charts} {u : a.Curves} {w : b.Curves}
    (ha : a.installs.{v} l u W) (hb : b.installs.{v} r w W) :
    (a.plus b).installs.{v} (l,r) (u,w) W := by
  unfold Plan.installs at *
  eventually M =>
  intro _ _ _ _ S _ s I _ _ _ X A D ev Ctr y big hy arrows
  cases ev with
  | @plus _ _ i _ _ _ j _ _ _ X Y F G D E v₀ v₁ =>
    change List.Forall₂ s.sameArrow (a.arrows ++ b.arrows)
      (evaluatedArrows v₀ ++ evaluatedArrows v₁) at arrows
    have len : a.arrows.length = (evaluatedArrows v₀).length := a.arrow_count v₀
    have first : List.Forall₂ s.sameArrow a.arrows (evaluatedArrows v₀) := by
      have step := List.forall₂_take_append _ _ _ arrows
      rw [← len, List.take_left] at step
      exact step
    have second : List.Forall₂ s.sameArrow b.arrows (evaluatedArrows v₁) := by
      have step := List.forall₂_drop_append _ _ _ arrows
      rw [← len, List.drop_left] at step
      exact step
    obtain ⟨L, hl, pl, fl⟩ := ‡ha v₀ y big hy first
    obtain ⟨R, hr, pr, fr⟩ := ‡hb v₁ y big hy second
    let Z : Ctr → ★ℂ → ModuleFlag (★ℂ) (i ⊕ j) := fun c z =>
      (L a.tree.top c X F D z).plus (R b.tree.top c Y G E z)
    let Φ : (a.plus b).tree.VertexFrames S Ctr :=
      fun v => Option.elim v (atIndex Z) (Sum.elim L R)
    refine ⟨Φ, fun pk => ⟨hl pk, hr pk, ?_⟩, ?_, ?_⟩
    · intro c β _ t
      simp [Φ, atIndex, Z]
      rfl
    · intro c z hn
      obtain ⟨U, hu, eu⟩ := pl c z hn
      obtain ⟨V, hv, ev⟩ := pr c z hn
      have ix := (Evaluation.plus v₀ v₁).root_eq (‡(standardSums (a.plus b).tree))
      change ixOf (i ⊕ j) = ☆((a.plus b).tree.root) at ix
      rw [(a.plus b).tree_root] at ix
      obtain ⟨Q, hQ⟩ := (‡((a.plus b).exists_read (l, r) (u, w)) ix (y c) z).exists
      refine ⟨Q, hQ, ?_⟩
      rw [‡(Plan.isRead.plus a b l r u w) (y c) z U V Q hu hv hQ, ← eu, ← ev]
      simp [Φ, OrdinaryTree.top, Plan.tree, atIndex, Z]
    · rintro (k | k) c z hz
      · exact fl k c z hz
      · exact fr k c z hz

variable {f : Arrow R m n} {ag : f.agrees φ B C}

set_option maxHeartbeats 400000 in
private theorem Plan.install_map {d : Plan φ m B F} {epi : Function.Surjective f.betti.mulVec}
    {l : d.Charts} {u : d.Curves} {t : MinorData m n} {g : Grading n}
    (child : d.installs.{v} l u W) (vertex : (d.map f ag epi).atVertex l g u W)
    (est : d.atImage f ag epi l t u W) (hB : PeriodBound B W) (hC : PeriodBound C W) :
    (d.map f ag epi).installs.{v} l u W := by
  unfold Plan.installs at *
  eventually M =>
  intro _ _ _ _ S _ s I _ _ _ X A D ev Ctr y big hy arrows
  obtain ⟨Q, hQ, cost⟩ := ‡vertex.install ev y big hy
  cases ev with
  | @map _ _ i _ _ _ _ _ _ _ Y _ v H E _ a _ _ _ _ =>
    let edge : StageArrow S := { I := i, J := I, dr := v, betti := Y.rat X v }
    have ord := last_order (r := s.sameArrow) (a := d.arrows) (c := evaluatedArrows a)
      (x := ⟨m, n, f⟩) (y := edge) arrows
    obtain ⟨L, hl, pl, fl⟩ := ‡child a y big hy ord.1
    let Φ : (d.map f ag epi).tree.VertexFrames S Ctr := fun k => Option.elim k Q L
    refine ⟨Φ, fun pk => ⟨hl pk, ?_, cost pk⟩, hQ, fl⟩
    intro c β w t
    obtain ⟨U, hu, eu⟩ := pl c t.s t.nonzero
    obtain ⟨V, hv, ev⟩ := hQ c t.s t.nonzero
    obtain ⟨e, q, he, hq, _⟩ := ord.2
    change SplitEpi (Poly (S.puff β)) (L d.tree.top c Y H E t.s)
      (Q c X (H.map (castL v)) D t.s) ((Y.rat X v (pk c)).map (Rat.castHom (★ℂ)))
    rw [eu, ev]
    exact ‡(est.stage hB hC) s edge e q ord.2 he hq (y c) (pk c) t.s U V (hy c)
      (big β w) t.radius hu hv

set_option maxHeartbeats 400000 in
private theorem Plan.install_comap {d : Plan φ n C G} {mono : Function.Injective f.betti.mulVec}
    {l : d.Charts} {u : d.Curves} {t : MinorData n m} {g : Grading m}
    (child : d.installs.{v} l u W) (vertex : (d.comap f ag mono).atVertex l g u W)
    (est : d.atInverse f ag mono l t u W) (hB : PeriodBound B W) (hC : PeriodBound C W) :
    (d.comap f ag mono).installs.{v} l u W := by
  unfold Plan.installs at *
  eventually M =>
  intro _ _ _ _ S _ s I _ _ _ X A D ev Ctr y big hy arrows
  obtain ⟨Q, hQ, cost⟩ := ‡vertex.install ev y big hy
  cases ev with
  | @comap _ _ _ _ _ _ j _ _ _ _ Y v H _ E a _ _ _ _ =>
    let edge : StageArrow S := { I := I, J := j, dr := v, betti := X.rat Y v }
    have ord := last_order (r := s.sameArrow) (a := d.arrows) (c := evaluatedArrows a)
      (x := ⟨m, n, f⟩) (y := edge) arrows
    obtain ⟨L, hl, pl, fl⟩ := ‡child a y big hy ord.1
    let Φ : (d.comap f ag mono).tree.VertexFrames S Ctr := fun k => Option.elim k Q L
    refine ⟨Φ, fun pk => ⟨hl pk, ?_, cost pk⟩, hQ, fl⟩
    intro c β w t
    obtain ⟨U, hu, eu⟩ := hQ c t.s t.nonzero
    obtain ⟨V, hv, ev⟩ := pl c t.s t.nonzero
    obtain ⟨e, q, he, hq, _⟩ := ord.2
    change SplitMono (Poly (S.puff β)) (Q c X (H.comap (castL v)) D t.s)
      (L d.tree.top c Y H E t.s) ((X.rat Y v (pk c)).map (Rat.castHom (★ℂ)))
    rw [eu, ev]
    exact ‡(est.stage hB hC) s edge e q ord.2 he hq (y c) (pk c) t.s U V (hy c)
      (big β w) t.radius hu hv

/-- After fixing the ordinary readings and their bounds, all stage evaluations
with the given list of arrows admit the simultaneous readings. The assignment
of flags precedes the choice of picks, and each occurrence keeps its own flag. -/
theorem Plan.installs_of_estimates (d : Plan φ m B F) (l : d.Charts) (r : d.Orders)
    (u : d.Curves) (est : d.estimates l r u W) (per : d.periods W) :
    d.installs.{v} l u W := by
  induction d with
  | fuel s => exact install_fuel s (g := r) est
  | @plus i j _ _ _ _ a b ha hb =>
    change a.Charts × b.Charts at l
    change a.Curves × b.Curves at u
    change Grading (FI.of (i.α ⊕ j.α)) × a.Orders × b.Orders at r
    obtain ⟨_, ea, eb⟩ := est
    obtain ⟨pa, pb⟩ := per
    exact install_plus (ha l.1 r.2.1 u.1 ea pa) (hb l.2 r.2.2 u.2 eb pb)
  | @map i j _ _ _ a f ag epi ha =>
    change Grading j × MinorData i j × a.Orders at r
    obtain ⟨v, e, c⟩ := est
    obtain ⟨p, hB, hC⟩ := per
    exact install_map (g := r.1) (t := r.2.1) (ha l r.2.2 u c p) v e hB hC
  | @comap i j _ _ _ a f ag mono ha =>
    change Grading i × MinorData j i × a.Orders at r
    obtain ⟨v, e, c⟩ := est
    obtain ⟨p, hB, hC⟩ := per
    exact install_comap (g := r.1) (t := r.2.1) (ha l r.2.2 u c p) v e hB hC

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
