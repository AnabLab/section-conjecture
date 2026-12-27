import SectionConjecture.LogBound.PlaneAnchor.PinchRank
import SectionConjecture.LogBound.PlaneAnchor.WaistReadings
import SectionConjecture.LogBound.PlaneAnchor.IntegralWaist
import Mathlib.Data.Fintype.Option

/-!
# Integral characters for the non-tree waists

Use excision for the two-component smoothing. Restriction to all the
waists has image of codimension one. The signed relation on the joining
component determines the tree coordinate, so a vector satisfying that
relation extends over the smooth curve rationally. The integral extension
uses the coefficient comparison in degree two, before any marking.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti Module
open scoped unitInterval

variable {G : Type} [Fintype G]

private theorem extend_vector {V : Type} [AddCommGroup V] [Module ℚ V]
    (b : V ≃ₗ[ℚ] (Option G → ℚ)) (S : Submodule ℚ V)
    (h : finrank ℚ S + 1 = finrank ℚ V)
    (a : G → ℤ)
    (rel : ∀ v ∈ S, b v none = -∑ i, (a i : ℚ) * b v (some i))
    (v : V) (hv : b v none = -∑ i, (a i : ℚ) * b v (some i)) : v ∈ S := by
  have : FiniteDimensional ℚ V := Module.Finite.equiv b.symm
  let l : S →ₗ[ℚ] G → ℚ :=
    LinearMap.pi fun i => (LinearMap.proj (some i)).comp (b.toLinearMap.comp S.subtype)
  have unique (x y : V) (hx : b x none = -∑ i, (a i : ℚ) * b x (some i))
      (hy : b y none = -∑ i, (a i : ℚ) * b y (some i))
      (hs : ∀ i, b x (some i) = b y (some i)) : x = y := by
    apply b.injective
    funext e
    cases e with
    | none => simp only [hx, hy, hs]
    | some i => exact hs i
  have hi : Function.Injective l := fun x y h =>
    Subtype.ext (unique _ _ (rel _ x.property) (rel _ y.property) (congrFun h))
  have hn : finrank ℚ S = finrank ℚ (G → ℚ) := by
    rw [b.finrank_eq, finrank_pi, Fintype.card_option] at h
    rw [finrank_pi]
    exact Nat.add_right_cancel h
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hn).mp hi
    (fun i => b v (some i))
  exact (unique _ _ (rel _ w.property) hv (congrFun hw)) ▸ w.property

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace (Option G)] [DiscreteTopology (Option G)]
    {i : C(Option G, X)} {f : C(Y, X)}
    {g : C(Option G × Circle, Option G)} {j : C(Option G × Circle, Y)}

/-- An arbitrary integral vector on the non-tree waists can be prescribed
by a single integral cohomology class. This gives the first group of
intersection characters for the primitive loop criterion. -/
theorem prescribe_waists
    (m : Cx.IsCart (pull ℤ i) (pull ℤ f) (pull ℤ g) (pull ℤ j))
    (m' : Cx.IsCart (pull ℚ i) (pull ℚ f) (pull ℚ g) (pull ℚ j))
    (hE : Subsingleton (cohom ℤ (Option G) 1))
    (hX : Function.Injective (extendH ℤ ℚ X 2))
    (hx : finrank ℚ (cohom ℚ X 2) = 2)
    (hy : finrank ℚ (cohom ℚ Y 2) = 1)
    {z : Option G → Circle} (u : ∀ e, Path (z e) (z e))
    (hu : ∀ e (t : I), u e t = z e * Circle.exp (2 * Real.pi * (t : ℝ)))
    (a : G → ℤ)
    (rel : ∀ y : cohom ℚ Y 1,
      loopValue (((u none).map (waistIn none).continuous).map j.continuous) y =
        -∑ k, (a k : ℚ) * loopValue
          (((u (some k)).map (waistIn (some k)).continuous).map j.continuous) y)
    (v : G → ℤ) :
    ∃ y : cohom ℤ Y 1, ∀ k,
      loopValue (((u (some k)).map (waistIn (some k)).continuous).map j.continuous) y = v k := by
  let b := waistReadEquiv u hu
  let W := Option G × Circle
  have : FiniteDimensional ℚ (cohom ℚ (Option G × Circle) 1) := Module.Finite.equiv b.symm
  let d : Option G → ℤ := fun e => Option.elim e (-∑ k, a k * v k) v
  obtain ⟨w, hw⟩ := waist_readings u hu d
  have hw' (e) : b (extendH ℤ ℚ W 1 w) e = (d e : ℚ) := by
    change loopValue ((u e).map (waistIn e).continuous) (extendH ℤ ℚ W 1 w) = _
    rw [extendH_apply, loopValue_post, hw]
    rfl
  have hs := waist_rank m' (waist_two _) hx hy
  have hl : extendH ℤ ℚ W 1 w ∈ LinearMap.range (pullH ℚ j 1) := by
    refine extend_vector b _ hs a ?_ _ ?_
    · rintro _ ⟨y, rfl⟩
      have hb (e) : b (pullH ℚ j 1 y) e =
          loopValue (((u e).map (waistIn e).continuous).map j.continuous) y :=
        loopValue_pull j _ y
      simpa only [hb] using rel y
    · simp only [hw', d, Option.elim_none, Option.elim_some, Int.cast_neg, Int.cast_sum, Int.cast_mul]
  obtain ⟨y, hy⟩ := integral_waist_lift m m' hE hX w hl
  refine ⟨y, fun k => ?_⟩
  rw [← loopValue_pull, hy, hw]
  rfl

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
