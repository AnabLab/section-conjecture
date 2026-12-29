import SectionConjecture.LogBound.PlaneAnchor.NeckLifts
import SectionConjecture.LogBound.PlaneAnchor.TurnReading

/-!
# Sweeping the exact cylinders of the marked periods

Specialize the product to the first mark of each lifted turn. Its necks
are precisely the ones parametrizing the readings, so the based loops
can be chosen using those same parametrizations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Smoothing.Necks Filter Topology
open scoped unitInterval

variable {S G E X O J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {P : H.Product π j V O} (base : ∀ z, π (j z) = z.val.1)

include base in
private theorem turn_at {Y : Type} [TopologicalSpace Y] {i : C(Y, X)}
    (a : C(I, ↥V)) (ha : a 1 = a 0) {s : ↥V} (hs : s = a 0)
    (D : P.Slice s i) (L : Option E → C(I, ℂ)) (hl : ∀ e t, (L e t).re < 0)
    (gain : ∀ e, L e 1 = L e 0 + spin)
    (m : ∀ e t, (A e).Cylinder F (a t).val (u e) (v e) (neck (u e) (v e) (L e t)))
    {L₀ : Option E → ℂ} (he : ∀ e, L e 0 = L₀ e)
    (n : ∀ e, (A e).Cylinder F s.val (u e) (v e) (neck (u e) (v e) (L₀ e))) :
    Nonempty (Turn π (fun t => (a t).val) i D.old
      (assemble fun e => (n e).place D.affine)) := by
  subst s
  obtain rfl : L₀ = fun e => L e 0 := funext fun e => (he e).symm
  have eq : (fun e => (n e).place D.affine) = (fun e => (m e 0).place D.affine) := by
    funext e
    exact congrArg (D.affine.comp ·) ((n e).same_lift (m e 0))
  rw [eq]
  exact D.turn a ha base L hl gain m

include base in
/-- Every sufficiently close point and every logarithmic lift admit a turn
of the actual integral representatives in any realization of that fibre. -/
theorem reading_turn [Finite E] (P : H.Product π j V O)
    (R : ∀ e, Reading (A e) p g B (u e) (v e) (c e))
    (hv : V ∈ 𝓝 (p, g, (0 : ℂ))) :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∃ hy : y ∈ V,
      ∀ τ, Complex.exp (spin * τ) = y.2.2 →
      ∀ (Y : Type) [TopologicalSpace Y] (i : C(Y, X)) (D : P.Slice ⟨y, hy⟩ i)
        (n : ∀ e, (R e).Realization F y τ),
        Nonempty (Turn π (circleAt y) i D.old
          (assemble fun e => (n e).cylinder.place D.affine)) := by
  filter_upwards [H.turn_readings R hv P.sub, hv] with y h hy
  refine ⟨hy, fun τ hτ Y _ i D n => ?_⟩
  let a : C(I, ↥V) := ⟨fun t => ⟨circleAt y t, h.1 t⟩, (circleAt y).continuous.subtype_mk _⟩
  have ha : a 1 = a 0 := Subtype.ext ((circleAt_one y).trans (circleAt_zero y).symm)
  choose L _eq init gain cyl using h.2 τ hτ
  let m := fun e t => Classical.choice (cyl e t).2
  exact turn_at base a ha (Subtype.ext (circleAt_zero y).symm) D L
    (fun e t => (cyl e t).1) gain m init (fun e => (n e).cylinder)

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
