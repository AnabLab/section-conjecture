import SectionConjecture.LogBound.KummerPanel.Arithmetic
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Reading the Kummer shift from the continued logarithm

Work with arbitrary points and specified logarithms at the two ends.
The logarithm continued from the source differs from the prescribed
one at the target by an integral multiple of the period. The Kummer
shift is that integer, read in the dyadic integers.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.CurveAnchor

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open PeriodLemmas.Kummer
open scoped unitInterval

attribute [local instance] etaleAnFacts

variable {D : Hall} {s t : D.Pt} {y : D.Aˣ} {a b : ℂ}

lemma log_point (h : Complex.exp a = s y) : Log (D.seat s) y a := by
  change Complex.exp a = (Sp.pt s.toRingHom).toRingHom y
  rw [Sp.toRingHom_pt]
  exact h

private lemma walk (p : Path s t) (c : I → ℂ) (hc : Continuous c)
    (hp : ∀ i, Complex.exp (c i) = p i y) :
    shift 2 y (c 0) (c 1) (D.sail ⟦p⟧) = 0 := by
  rcases p with ⟨g, rfl, rfl⟩
  let u : Path (0 : I) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  have h := shift_walk 2 (y := y) (D.seat.comp g) ⟨c,hc⟩
    (fun i => log_point (hp i)) ⟦u⟧
  erw [← Arch.path_map g D.seat ⟦u⟧] at h
  exact h

private lemma continued (p : Path s t) (ha : Complex.exp a = s y) :
    ∃ c : I → ℂ, Continuous c ∧ c 0 = a ∧ ∀ i, Complex.exp (c i) = p i y := by
  let f : C(I, {w : ℂ // w ≠ 0}) :=
    ⟨fun i => ⟨p i y, (y.isUnit.map (p i).toRingHom).ne_zero⟩,
      ((Sol.continuous_apply (y : D.A)).comp p.continuous).subtype_mk _⟩
  have h : Complex.exp a = p 0 y := by rw [p.source, ha]
  have : ContractibleSpace I := (convex_Icc (𝕜 := ℝ) 0 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (𝕜 := ℝ) 0 1).locallyPathConnectedSpace
  obtain ⟨g, ⟨h0,hg⟩, _⟩ :=
    Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 a (Subtype.ext h)
  exact ⟨g, g.continuous, h0, fun i => congrArg Subtype.val (congrFun hg i)⟩

/-- The signed winding is the integer added to the *target*
logarithm to obtain the continuation from the source. -/
theorem winding (p : Path s t) (ha : Complex.exp a = s y) (hb : Complex.exp b = t y) :
    ∃ (c : I → ℂ) (k : ℤ), Continuous c ∧ (∀ i, Complex.exp (c i) = p i y) ∧
      c 0 = a ∧ c 1 = b + k * tau ∧ shift 2 y a b (D.sail ⟦p⟧) = k := by
  obtain ⟨c, hc, rfl, hp⟩ := continued p ha
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp (c 1) = Complex.exp b by rw [hp, p.target, hb])
  refine ⟨c, k, hc, hp, rfl, hk, shift_eq 2 fun n => ?_⟩
  have h := traces_shift 2 (log_point ha)
    (log_point (s := t) (y := y) (a := c 1) (by rw [hp, p.target])) (D.sail ⟦p⟧) n
  rw [walk p c hc hp, twist_zero, mul_one] at h
  rw [KummerPanel.twist_intCast, ← fraction_add, ← show c 1 = b + k * tau from hk]
  exact h

end SectionConjecture.LogBound.CurveAnchor
