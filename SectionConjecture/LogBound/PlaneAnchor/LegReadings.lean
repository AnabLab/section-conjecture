import SectionConjecture.LogBound.PlaneAnchor.VerticalLeg
import SectionConjecture.LogBound.PlaneAnchor.PolygonCost
import SectionConjecture.LogBound.PlaneAnchor.WordCost
import Mathlib.Topology.Order.ProjIcc

/-!
# The cost of all marked words from the local adjoint formula

An adjoint cochain on the punctured affine curve may be chosen separately
for each parameter. Its class is prescribed, as is its evaluation on every
straight lifted leg. We keep the actual ordinate of that lift in the integral.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb.Vertical

open OAI.NumberTheory.Transcendence Geo Betti
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open Matrix
open scoped unitInterval

variable {X n : Type} [TopologicalSpace X] {m d : ℕ} {c : ℝ}
  {V : Vertical X m d} {g : Growth X}

def ordinate {q : V.Tests c} {x y : q.Curve} (p : Path x y) (t : ℝ) : ℂ :=
  (p (Set.projIcc 0 1 zero_le_one t)).val.2

/-- All lifts of one fixed projected segment. -/
structure Lift (V : Vertical X m d) (c : ℝ) (i : Fin m) (k : Fin 7) where
  q : V.Tests c
  x : q.Curve
  y : q.Curve
  p : Path x y
  projects : ∀ t : I, q.abscissa (q.project (p t)) = testLeg q.val i k t

/-- One polynomial numerator and the cochain representing its periods
on every test. -/
structure Column (V : Vertical X m d) (c : ℝ) (g : Growth X) where
  J : Type
  [fin : Fintype J]
  a : J → X → ℂ
  r : J → ℕ
  s : J → ℕ
  cost : ∀ j, g.Bound (a j)
  z : ∀ q : V.Tests c, (cochain ℂ q.Curve).E 1
  cycle : ∀ q, (cochain ℂ q.Curve).Cycle (z q)
  leg : ∀ (i : Fin m) (k : Fin 7) (l : Lift V c i k),
    let x := testLeg l.q.val i k
    let y := ordinate l.p
    let t := l.q.val.1
    pathEval l.p (z l.q) = ∫ u in (0 : ℝ)..1,
      (∑ j, a j t * x u ^ r j * y u ^ s j) * testSpeed l.q.val i k /
        (V.P (t, x u)).derivative.eval (y u)

attribute [instance] Column.fin

variable (h : V.Paid g) (hc : 0 < c) (A : V.Column c g)

include h hc in
theorem Column.all_legs :
    ∃ N : ℕ, ∀ (i : Fin m) (k : Fin 7) (l : Lift V c i k),
      ‖pathEval l.p (A.z l.q)‖ ≤ g.base l.q.val.1 ^ N := by
  have one (i : Fin m) (k : Fin 7) :
      ∃ N : ℕ, ∀ l : Lift V c i k, ‖pathEval l.p (A.z l.q)‖ ≤ g.base l.q.val.1 ^ N := by
    have cont (l : Lift V c i k) : Continuous (ordinate l.p) := by
      unfold ordinate
      fun_prop
    have root (l : Lift V c i k) (t : I) :
        V.equation (l.q.val.1, testLeg l.q.val i k t, ordinate l.p t) = 0 := by
      rw [← l.projects t, ordinate, Set.projIcc_of_mem _ t.property]
      exact (l.p t).property
    obtain ⟨N, hN⟩ := h.integral (fun l : Lift V c i k => l.q) hc i k A.a A.r A.s
      A.cost (fun l => ordinate l.p) (fun l => (cont l).continuousOn) root
    exact ⟨N, fun l => by rw [A.leg i k l]; exact hN l⟩
  choose n hn using one
  let N (p : Fin m × Fin 7) := n p.1 p.2
  exact ⟨Finset.univ.sup N, fun i k l => (hn i k l).trans
    (pow_le_pow_right₀ (g.one _) (Finset.le_sup (f := N) (Finset.mem_univ (i, k))))⟩

include h hc in
theorem Column.read [Fintype n] [DecidableEq n]
    (P : X → GL n ℂ) (k : n) (L : Label.Loops m d c V.branch V.equation)
    (v : ∀ q : V.Tests c, n → cohom ℂ q.Curve 1) (ind : ∀ q, LinearIndependent ℂ (v q))
    (rep : ∀ q, (cochain ℂ q.Curve).cl (A.z q) = ∑ j, (P q.val.1).val j k • v q j)
    (w : TestWord m d) :
    ∃ N : ℕ, ∀ (q : V.Tests c) (u : (L.marked V.on_line v ind q).ClosedLift w),
      ‖∑ j, loopValue u.val (v q j) * (P q.val.1).val j k‖ ≤ g.base q.val.1 ^ N := by
  obtain ⟨N, e⟩ := A.all_legs h hc
  obtain ⟨M, hM⟩ := Growth.const (g := g) ((w.2.val.length : ℝ) * 9)
  refine ⟨M + N, ?_⟩
  intro q u
  have one (i : Fin m) {x y : q.Curve} (p : Path x y)
      (hp : ∀ t, q.project (p t) = L.γ q i t) :
      ‖pathEval p (A.z q)‖ ≤ 9 * g.base q.val.1 ^ N := by
    refine polygon_cost p (fun z => q.abscissa (q.project z))
      (fun j t => testLeg q.val i j t) ?_ ?_ (A.cycle q) ?_
    · intro j t r hr
      rw [hp, Label.abscissa, L.out q i j t r r.property hr]
      rfl
    · intro j t r hr
      rw [hp, Label.abscissa, L.back q i j t r r.property hr]
      rfl
    · exact fun j _ _ p eq => e i j ⟨q, _, _, p, eq⟩
  have hread {x : q.Curve} (p : Path x x) :
      ∑ j, loopValue p (v q j) * (P q.val.1).val j k = pathEval p (A.z q) := by
    rw [← loopValue_cl _ (A.cycle q), rep, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [loopValue_smul, smul_eq_mul, mul_comm]
  refine le_trans (le_of_eq (congrArg norm (hread u.val))) ?_
  rw [pow_add]
  refine (word_cost (V.on_line q) (L.γ q) (A.cycle q) one w.2.val u.val u.property).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((Real.le_norm_self _).trans (hM _))
    (pow_nonneg (g.nonneg _) _)

include h in
/-- The growth test from marked classes on the punctured affine curves and
the local integration rule. Neither moving lifts nor a choice of left
inverse are inputs. -/
theorem Paid.trials [SACoord X] [SASpace Set.univ X] [Fintype n] [DecidableEq n]
    (hD : SA Set.univ V.branch) (hF : SA Set.univ V.equation)
    (P : X → GL n ℂ)
    (data : ∀ c : ℝ, 0 < c → c ≤ 1 →
      ∃ v : ∀ q : V.Tests c, n → cohom ℂ q.Curve 1,
        (∀ q, LinearIndependent ℂ (v q)) ∧
        (∀ s : C(I, V.Tests c), ∃ a : n → cohom ℂ (Label.Surface s) 1,
          ∀ t k, v (s t) k = (pull ℂ (Label.includeAt s t)).H 1 (a k)) ∧
        ∀ k, ∃ A : V.Column c g, ∀ q, (cochain ℂ q.Curve).cl (A.z q) =
          ∑ j, (P q.val.1).val j k • v q j) :
    Nonempty (Trials g P) := by
  refine V.trials hD hF g P ?_
  intro c hc hc' L
  obtain ⟨v, ind, move, columns⟩ := data c hc hc'
  refine ⟨v, ind, move, ?_⟩
  intro w k
  obtain ⟨A, rep⟩ := columns k
  exact A.read h hc P k L v ind rep w

end SectionConjecture.LogBound.PlaneAnchor.Comb.Vertical
