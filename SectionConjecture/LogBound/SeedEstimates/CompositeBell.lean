import SectionConjecture.LogBound.SeedEstimates.CompositeSystem
import SectionConjecture.LogBound.SeedEstimates.CompositeChart
import SectionConjecture.LogBound.SeedEstimates.LocalShift

/-!
# The marking changes and auxiliary notes of the tensor grade

The auxiliary section is the given tuple of centres. No hypothesis
about spanning on a diagonal copy is used for these sections.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport Tangent
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open SectionConjecture.LogBound.LegendreBlock
open Matrix Filter Topology

variable {O : VariationTuple} {I : Type} [Fintype I] [DecidableEq I]
    (V : TensorPresentation O I) {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {H : Hall} (a : Marking P H) (f : ∀ j, Pass H (O.U j))

theorem shift_chain {x y z : O.Mark} (i : O.Same x y) (j : O.Same y z) (k : O.Same x z) :
    V.shift k = V.shift j * V.shift i := by
  apply TensorPresentation.inj_integer ℤ_[2]
  rw [map_mul, ← V.tr_shift, ← V.tr_shift, ← V.tr_shift, ← V.tr_then]
  exact congrArg V.tr (funext fun b => via_comp _ _ (i b) (j b))

theorem local_change (x y : P.Y) (h : P.co x = P.co y) :
    ∀ᶠ p : P.Y × P.Y in 𝓝 (x,y), ∀ g : P.co p.1 = P.co p.2,
      V.shift (compositeMark_same a f p.1 p.2 g) = V.shift (compositeMark_same a f x y h) := by
  have eq (s t : P.Y) (e : P.co s = P.co t) : H.loc (a.mark s) = H.loc (a.mark t) := by
    rw [a.agrees, a.agrees, show P.loc s = P.loc t from Subtype.ext e]
  have cont : Continuous (fun p : P.Y × P.Y => (a.mark p.1, a.mark p.2)) := by fun_prop
  filter_upwards [cont.continuousAt.eventually (local_shift (compositeSystem V f)
    (a.mark x) (a.mark y) (eq x y h))] with p hp
  intro g
  exact TensorPresentation.inj_integer ℚ (hp (eq p.1 p.2 g))

variable (δ : ∀ x ∈ P.landing, O.Same O.cp (compositeMark O a f x))

include δ in
theorem locally_marked (x : P.Y) (hx : x ∈ P.landing) :
    ∀ᶠ y in 𝓝 x, y ∈ P.landing → compositeMark O a f y = compositeMark O a f x := by
  have one (j : O.J) : ∀ᶠ y in 𝓝 x, y ∈ P.landing →
      compositeMark O a f y j = compositeMark O a f x j := by
    obtain ⟨e, h, he⟩ := (O.U j).covering.isLocalHomeomorph (compositeMark O a f x j)
    have c : Continuous (fun y => compositeMark O a f y j) :=
      (f j).lift.continuous.comp a.mark.continuous
    filter_upwards [c.continuousAt (e.open_source.mem_nhds h)] with y hy
    intro i
    apply e.injOn hy h
    rw [← he]
    exact Sol.ext (RingHom.congr_fun ((δ y i j).symm.trans (δ x hx j)))
  filter_upwards [eventually_all.mpr one] with y hy
  exact fun i => funext fun j => hy j i

variable (v : I → I → ℤ)

/-- Notes in the actual mark. Off the landing the value is immaterial. -/
def tensorBell (δ : ∀ x ∈ P.landing, O.Same O.cp (compositeMark O a f x)) (v : I → I → ℤ) :
    Bell P I := by
  classical
  refine ⟨I, fun i x => if h : x ∈ P.landing then (V.shift (δ x h)).val *ᵥ v i else 0, ?_⟩
  intro i x hx
  filter_upwards [locally_marked a f δ x hx] with y h
  intro hy
  rw [dite_eq_left hx, dite_eq_left hy]
  have eq : V.shift (δ y hy) = V.shift (δ x hx) := by
    congr 1
    exact h hy
  rw [eq]

theorem tensor_note (i : I) (x : P.Y) (hx : x ∈ P.landing) :
    (tensorBell V a f δ v).note i x = (V.shift (δ x hx)).val *ᵥ v i := by
  classical
  simp [tensorBell, hx]

theorem tensor_move (i : I) (x y : P.Y) (h : P.co x = P.co y) (hx : x ∈ P.landing) :
    (tensorBell V a f δ v).note i y =
    (V.shift (compositeMark_same a f x y h)).val *ᵥ (tensorBell V a f δ v).note i x := by
  have hy : y ∈ P.landing := by
    change (P.co y).2 = P.aux (P.co y).1
    rw [← h]
    exact hx
  rw [tensor_note V a f δ v i x hx, tensor_note V a f δ v i y hy,
    shift_chain V (δ x hx) (compositeMark_same a f x y h) (δ y hy), Units.val_mul,
    Matrix.mulVec_mulVec]

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
