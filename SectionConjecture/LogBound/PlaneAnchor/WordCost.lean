import SectionConjecture.LogBound.PlaneAnchor.ShortLifts
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Comb

open OAI.NumberTheory.Transcendence.Betti

/-- A cost per forward lift gives a bound for every closed lifted word,
with either orientation allowed for each letter. -/
theorem word_cost {B E A : Type} [TopologicalSpace B] [TopologicalSpace E]
    {p : E → B} (hp : IsCoveringMap p) {b : B} (γ : A → Path b b)
    {z : (cochain ℂ E).E 1} (hz : (cochain ℂ E).Cycle z) {R : ℝ}
    (single : ∀ i, ∀ {x y : E} (u : Path x y), (∀ t, p (u t) = γ i t) →
      ‖pathEval u z‖ ≤ R)
    (w : List (A × Bool)) {x : E} (q : Path x x)
    (hq : ∀ t, p (q t) =
      routeWord (fun i : A × Bool => if i.2 then (γ i.1).symm else γ i.1) w t) :
    ‖pathEval q z‖ ≤ w.length * R := by
  let letter (i : A × Bool) := if i.2 then (γ i.1).symm else γ i.1
  have step (i : A × Bool) (s : p ⁻¹' {b}) :
      ‖ShortLifts.weight hp hz (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (letter i))) s‖ ≤ R := by
    let L := hp.liftPath (letter i) s.val ((letter i).source.trans s.property.symm)
    have hL (t) : p (L t) = letter i t := congrFun (hp.liftPath_lifts ..) t
    let e : p ⁻¹' {b} := ⟨L 1, (hL 1).trans (letter i).target⟩
    let u : Path s.val e.val := ⟨L, hp.liftPath_zero .., rfl⟩
    rw [ShortLifts.weight_of_map hp hz _ s e (Path.Homotopic.Quotient.mk u) ?_]
    · change ‖pathEval u z‖ ≤ R
      rcases i with ⟨a, _ | _⟩
      · exact single a u hL
      · have rev : ∀ t, p (u.symm t) = γ a t := by
          intro t
          exact (hL (unitInterval.symm t)).trans (congrArg (γ a) (unitInterval.symm_symm t))
        simpa only [pathEval_symm hz, norm_neg] using single a u.symm rev
    · apply congrArg Path.Homotopic.Quotient.mk
      ext t
      exact hL t
  -- The next letter starts on the sheet reached by lifting the preceding letter.
  have bound (v : List (A × Bool)) (s : p ⁻¹' {b}) :
      ‖ShortLifts.weight hp hz (ShortLifts.wordClass letter v) s‖ ≤ v.length * R := by
    induction v generalizing s with
    | nil =>
      rw [ShortLifts.wordClass_nil, ShortLifts.weight_one]
      simp
    | cons i v ih =>
      rw [ShortLifts.wordClass_cons, ShortLifts.weight_mul]
      refine (norm_add_le _ _).trans ((add_le_add (step i s) (ih _)).trans ?_)
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  have hx : p x = b := by
    simpa only [Path.source] using hq 0
  let s : p ⁻¹' {b} := ⟨x, hx⟩
  rw [← ShortLifts.weight_loop hp hz (routeWord letter w) s q hq]
  exact bound w s

end SectionConjecture.LogBound.PlaneAnchor.Comb
