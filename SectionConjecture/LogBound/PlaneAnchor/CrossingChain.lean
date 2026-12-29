import SectionConjecture.LogBound.PlaneAnchor.WeightedPack
import SectionConjecture.LogBound.PlaneAnchor.NodeFinitePart
import SectionConjecture.LogBound.PlaneAnchor.ReadingCylinder

/-!
# Joining cuts on the axes of a node

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. The original return
can leave a box on the same branch that it entered. In that case
cross to an auxiliary cut on the other branch and come back. The
intermediate value of the common primitive cancels.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Filter MeasureTheory MvPolynomial Set Topology

variable {S G J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {p : S}
    {C : Chart S G} {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {r : ℝ}

local notation "Block" => PeriodBlock J (0 : ℂ) id (0 : ℂ)

/-- A chain of analytic crossings at zero free coefficient, indexed
by its endpoints in the central axes. -/
inductive CrossingChain (C : Chart S G) (p : S)
    (B : J → (S × G × ℂ) × ℂ × ℂ → ℂ) (r : ℝ) :
    ℂ × ℂ → ℂ × ℂ → Block → Prop
  | cross {u v c : ℂ} (R : Reading C p 0 B u v c) (hu : ‖u‖ < r) (hv : ‖v‖ < r) :
      CrossingChain C p B r (u, 0) (0, v) (R.crossingBlock R (fun _ => rfl)).timeSlice
  | back {x y : ℂ × ℂ} {D : Block} (h : CrossingChain C p B r x y D) :
      CrossingChain C p B r y x D.reverse
  | via {x y z : ℂ × ℂ} {D E : Block} (h : CrossingChain C p B r x z D)
      (k : CrossingChain C p B r y z E) :
      CrossingChain C p B r x y (PeriodBlock.pack ![D, E.reverse])

/-- Either branch can supply an endpoint. A cut has to miss
the origin so it can be continued on the smooth fibres. -/
def AxisCut (r : ℝ) (z : ℂ × ℂ) : Prop :=
  z.1 * z.2 = 0 ∧ z ≠ 0 ∧ ‖z‖ < r

private theorem AxisCut.cases' {z : ℂ × ℂ} (h : AxisCut r z) :
    (∃ u : ℂ, u ≠ 0 ∧ ‖u‖ < r ∧ z = (u, 0)) ∨
      ∃ v : ℂ, v ≠ 0 ∧ ‖v‖ < r ∧ z = (0, v) := by
  rcases mul_eq_zero.mp h.1 with e | e
  · exact Or.inr ⟨z.2, fun he => h.2.1 (Prod.ext e he),
      (norm_snd_le z).trans_lt h.2.2, Prod.ext e rfl⟩
  · exact Or.inl ⟨z.1, fun he => h.2.1 (Prod.ext he e),
      (norm_fst_le z).trans_lt h.2.2, Prod.ext rfl e⟩

/-- Given all the small crossings, join any ordered pair of cuts. -/
theorem CrossingChain.join (hr : 0 < r)
    (read : ∀ u v : ℂ, u ≠ 0 → v ≠ 0 → ‖u‖ < r → ‖v‖ < r →
      ∃ c, Nonempty (Reading C p 0 B u v c))
    {x y : ℂ × ℂ} (hx : AxisCut r x) (hy : AxisCut r y) :
    ∃ D, CrossingChain C p B r x y D := by
  obtain ⟨t, ht, ht'⟩ := exists_between hr
  have ht₀ := Complex.ofReal_ne_zero.mpr ht.ne'
  have htr : ‖(t : ℂ)‖ < r := by simpa [abs_of_pos ht] using ht'
  have single (u v : ℂ) (eu : u ≠ 0) (ev : v ≠ 0) (hu : ‖u‖ < r) (hv : ‖v‖ < r) :
      ∃ D, CrossingChain C p B r (u, 0) (0, v) D := by
    obtain ⟨c, ⟨R⟩⟩ := read u v eu ev hu hv
    exact ⟨_, .cross R hu hv⟩
  rcases hx.cases' with ⟨u, eu, hu, rfl⟩ | ⟨u, eu, hu, rfl⟩ <;>
    rcases hy.cases' with ⟨v, ev, hv, rfl⟩ | ⟨v, ev, hv, rfl⟩
  · obtain ⟨_, h⟩ := single u t eu ht₀ hu htr
    obtain ⟨_, k⟩ := single v t ev ht₀ hv htr
    exact ⟨_, h.via k⟩
  · exact single _ _ eu ev hu hv
  · obtain ⟨_, h⟩ := single _ _ ev eu hv hu
    exact ⟨_, h.back⟩
  · obtain ⟨_, h⟩ := single t u ht₀ eu htr hu
    obtain ⟨_, k⟩ := single t v ht₀ ev htr hv
    exact ⟨_, h.back.via k.back⟩

variable [Fintype J] {F : Pencil S G} {a : S → ℂ × ℂ} {o : ℂ × ℂ}
    {w : J → ℂ} {P Q : MvPolynomial (Fin 2) ℂ}

/-- The finite part is independent of the auxiliary cut, of the
logarithms and of the number of returns to the node. -/
theorem CrossingChain.value {x y : ℂ × ℂ} {D : Block} (h : CrossingChain C p B r x y D)
    (M : C.CentralPrimitive F p 0 o B w P Q) (hr : r ≤ M.r) :
    (fun j => D.total j 0) ⬝ᵥ w = M.value y - M.value x := by
  induction h with
  | cross R hu hv =>
    exact M.crossing_value R R (fun _ => rfl) (hu.trans_le hr) (hv.trans_le hr)
  | back _ ih => rw [PeriodBlock.weighted_reverse, ih, neg_sub]
  | via _ _ ih ik => exact PeriodBlock.weighted_pair ih ik

end SectionConjecture.LogBound.PlaneAnchor.Node
