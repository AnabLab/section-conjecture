import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import Mathlib.Topology.Homotopy.Lifting

/-!
# Constancy of lifted loop readings

This file proves the constancy of the closing test and the cohomology reading of a
continuously lifted word, as required by C2.9 of the curve construction on issue #2721
(issue #3148). The reading is unchanged because the two side paths of the lifted square
agree, so their cocycle evaluations cancel.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

namespace LiftReadout

/-- A square with loop-shaped horizontal edges has constant cohomology reading. -/
lemma loopValue_eq_of_square {X A : Type} [TopologicalSpace X] [AddCommGroup A]
    (H : C(I × I, X)) {b : I → X} (q : ∀ t, Path (b t) (b t))
    (hq : ∀ t u, q t u = H (u, t)) (c : cohom A X 1) (t : I) :
    loopValue (q t) c = loopValue (q 0) c := by
  have : ContractibleSpace I := contractible_interval
  let r (s : I) : Path ((0 : I), s) (1, s) := Path.id.prod (Path.refl s)
  let a : Path (0 : I) t := PathConnectedSpace.somePath 0 t
  let l : Path ((0 : I), (0 : I)) (0, t) := (Path.refl 0).prod a
  let v : Path ((1 : I), (0 : I)) (1, t) := (Path.refl 1).prod a
  obtain ⟨d, hd, rfl⟩ := OAI.NumberTheory.Transcendence.Cx.cl_surj c
  have hh := pathEval_homotopic hd
    ((SimplyConnectedSpace.paths_homotopic ((r 0).trans v) (l.trans (r t))).map H)
  simp only [Path.map_trans, pathEval_trans hd] at hh
  have hr (s : I) : pathEval ((r s).map H.continuous) d = pathEval (q s) d := by
    exact DFunLike.congr_fun (pathEval_congr (fun u ↦ (hq s u).symm)) d
  have hv : pathEval (v.map H.continuous) d = pathEval (l.map H.continuous) d := by
    apply DFunLike.congr_fun (pathEval_congr ?_) d
    intro u
    change H (1, a u) = H (0, a u)
    rw [← hq (a u) 1, ← hq (a u) 0, Path.target, Path.source]
  rw [hr 0, hr t, hv, add_comm] at hh
  simpa only [loopValue_cl _ hd] using (add_left_cancel hh).symm

end LiftReadout

/-- Both the closure test and the value when closed persist along the path. -/
theorem lifted_word {B E X A : Type} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace X] [AddCommGroup A] {p : E → B} (hp : IsCoveringMap p)
    (m : C(E, X)) (c : cohom A X 1)
    (F : C(I × I, B)) (base : C(I, E))
    (h₀ : ∀ t, F (0, t) = p (base t)) (h₁ : ∀ t, F (1, t) = p (base t)) :
    ∃ G : C(I × I, E), (∀ t, G (0, t) = base t) ∧ (∀ v, p (G v) = F v) ∧
      ((∀ t, G (1, t) ≠ base t) ∨
        ∃ z : A, ∀ t, ∃ q : Path (base t) (base t), (∀ u, q u = G (u, t)) ∧
          loopValue (q.map m.continuous) c = z) := by
  classical
  let G := hp.liftHomotopy F base h₀
  have hG₀ : ∀ t, G (0, t) = base t := hp.liftHomotopy_zero F base h₀
  have hG : ∀ v, p (G v) = F v := fun v ↦
    congrFun (hp.liftHomotopy_lifts F base h₀) v
  refine ⟨G, hG₀, hG, ?_⟩
  by_cases hn : ∀ t, G (1, t) ≠ base t
  · exact Or.inl hn
  · push Not at hn
    obtain ⟨t₀, ht₀⟩ := hn
    have hG₁ : ∀ t, G (1, t) = base t := by
      apply congrFun (hp.eq_of_comp_eq
        (G.continuous.comp (Continuous.prodMk_right 1)) base.continuous ?_ t₀ ht₀)
      exact funext fun t ↦ (hG (1, t)).trans (h₁ t)
    let q (t : I) : Path (base t) (base t) :=
      ⟨⟨fun u ↦ G (u, t), G.continuous.comp (Continuous.prodMk_left t)⟩, hG₀ t, hG₁ t⟩
    refine Or.inr ⟨loopValue ((q 0).map m.continuous) c, fun t ↦ ⟨q t, fun _ ↦ rfl, ?_⟩⟩
    exact LiftReadout.loopValue_eq_of_square (m.comp G)
      (fun t ↦ (q t).map m.continuous) (fun _ _ ↦ rfl) c t

end SectionConjecture.LogBound.PlaneAnchor.Comb
