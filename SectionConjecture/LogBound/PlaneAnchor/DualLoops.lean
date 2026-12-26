import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
import OAI.NumberTheory.Transcendence.Geo.Gauge.Ordinary
import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Loops reading a prescribed lattice vector

Let `b` be an integral basis of the rational degree-one cohomology of a path-connected fibre,
and let `x` be a point of the fibre. `Integral.dual_loops` shows that every integral vector is
the vector of readings of one loop at `x` on the basis `b`. In particular there are loops at `x`
dual to `b`. This is used in C2 step 4 of the plan on issue #2721.

* The basis vectors lift to integral classes, whose characters give a homomorphism `E` from the
  fundamental group to `ℤ ^ ι` (`DualLoops.loopValue_castB` compares the readings).
* Every character of the fundamental group with values in `ℤ` is a degree-one integral class
  (`Betti.character_bijective`), hence an integral combination of the components of `E`; the
  combination is unique, because `b` is linearly independent and loops detect classes.
* A homomorphism to `ℤ ^ ι` with these two properties is onto
  (`DualLoops.surjective_of_forms`): its image is a free `ℤ`-module, the two properties give a
  retraction of `ℤ ^ ι` onto it, and the retraction is the identity.

No finiteness of the fundamental group is needed, and `ι` may be empty.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Integral

open AlgebraicGeometry Module OAI.NumberTheory.Transcendence Betti

namespace DualLoops

/-- A homomorphism `E` from an additive group to `ℤ ^ ι` is onto if every integral character is
an integral combination of the components of `E`, and these components are independent. -/
theorem surjective_of_forms {G ι : Type*} [AddGroup G] [Fintype ι] (E : G →+ (ι → ℤ))
    (span : ∀ χ : G →+ ℤ, ∃ a : ι → ℤ, ∀ g, χ g = ∑ i, a i * E g i)
    (indep : ∀ a : ι → ℤ, (∀ g, ∑ i, a i * E g i = 0) → a = 0) :
    Function.Surjective E := by
  classical
  let L : Submodule ℤ (ι → ℤ) := AddSubgroup.toIntSubmodule E.range
  let B := Module.finBasis ℤ L
  let e : G →+ L := E.rangeRestrict
  choose a ha using fun k => span ((B.coord k).toAddMonoidHom.comp e)
  -- The coordinate forms of `L` extend to `ℤ ^ ι`, and `L` is recovered from them.
  have retract (g : G) (j : ι) : ∑ k, (∑ i, a k i * E g i) * (B k : ι → ℤ) j = E g j := by
    have h := congrArg (fun l : L => (l : ι → ℤ) j) (B.sum_repr (e g))
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h
    rw [← ha k g]
    rfl
  -- The extended forms define the identity of `ℤ ^ ι`.
  have key (j : ι) : (fun i => ∑ k, a k i * (B k : ι → ℤ) j) = Pi.single j 1 := by
    refine sub_eq_zero.mp (indep _ fun g => ?_)
    have h := retract g j
    simp only [Finset.sum_mul] at h
    rw [Finset.sum_comm] at h
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [sub_eq_zero]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_)
      (h.trans ?_)
    · ring
    · simp [Pi.single_apply]
  intro w
  have hw : ∑ k, (∑ i, a k i * w i) • (B k : ι → ℤ) = w := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ i, ∑ k, a k i * w i * (B k : ι → ℤ) j
        = ∑ i, (∑ k, a k i * (B k : ι → ℤ) j) * w i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i, (Pi.single j 1 : ι → ℤ) i * w i :=
          Finset.sum_congr rfl fun i _ => by rw [← congrFun (key j) i]
      _ = w j := by simp [Pi.single_apply]
  have hL : w ∈ L := by
    rw [← hw]
    exact L.sum_mem fun k _ => L.smul_mem _ (B k).2
  exact hL

/-- The reading of the rational image of an integral class is its integral reading. -/
theorem loopValue_castB {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ) {x : X.pt s} (p : Path x x)
    (y : (Cell.single X).HB s ℤ 1) :
    loopValue p (Cell.singleB s ℚ 1 X ((Cell.single X).castB s 1 ℤ ℚ y)) =
      ((loopValue p (Cell.singleB s ℤ 1 X y) : ℤ) : ℚ) := by
  rw [Cell.singleB_castB, extendH_apply, loopValue_post]
  rfl

end DualLoops

/-- Given the integral cohomology basis in a marking, represent every integral
vector of readings by a single loop at any specified base point. -/
theorem dual_loops {R : Type} [CommRing R] (X : SchFT R) (s : (Sp R).pt ℂ)
    [PathConnectedSpace (X.pt s)] (x : X.pt s) {ι : Type} [Fintype ι]
    (b : Basis ι ℚ ((Cell.single X).HB s ℚ 1))
    (hb : (Cell.single X).IntegralBasis s 1 b) (v : ι → ℤ) :
    ∃ p : Path x x, ∀ i, loopValue p (Cell.singleB s ℚ 1 X (b i)) = (v i : ℚ) := by
  choose y hy using hb.lift
  let E : Additive (FundamentalGroup (X.pt s) x) →+ (ι → ℤ) :=
    AddMonoidHom.pi fun i => character x (Cell.singleB s ℤ 1 X (y i))
  have hE (p : Path x x) (i : ι) :
      loopValue p (Cell.singleB s ℚ 1 X (b i)) = (E (loopClass p) i : ℚ) := by
    rw [← hy i]
    exact DualLoops.loopValue_castB X s p (y i)
  have hsum (p : Path x x) (a : ι → ℤ) :
      loopValue p (Cell.singleB s ℚ 1 X (∑ i, (a i : ℚ) • b i)) =
        ((∑ i, a i * E (loopClass p) i : ℤ) : ℚ) := by
    simp only [map_sum, map_smul, loopValue_smul, hE, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  have hsurj : Function.Surjective E := by
    refine DualLoops.surjective_of_forms E (fun χ => ?_) fun a ha => ?_
    · obtain ⟨c, rfl⟩ := (character_bijective (A := ℤ) (x := x)).2 χ
      obtain ⟨z, rfl⟩ := (Cell.singleB s ℤ 1 X).surjective c
      refine ⟨hb.coords z, fun g => ?_⟩
      obtain ⟨p, rfl⟩ := loopClass_surjective g
      refine Int.cast_injective (α := ℚ) ?_
      rw [← hsum, character_class, ← DualLoops.loopValue_castB]
      congr 2
      rw [← b.sum_repr ((Cell.single X).castB s 1 ℤ ℚ z)]
      exact Finset.sum_congr rfl fun i _ => congrArg (· • b i) (hb.coords_apply z i).symm
    · have h0 : ∑ i, (a i : ℚ) • b i = 0 := by
        refine (Cell.singleB s ℚ 1 X).injective (loopValue_ext_based (x := x) fun p => ?_)
        rw [hsum, ha, map_zero, map_zero, Int.cast_zero]
      funext i
      exact Int.cast_injective (Fintype.linearIndependent_iff.mp b.linearIndependent _ h0 i)
  obtain ⟨g, hg⟩ := hsurj v
  obtain ⟨p, rfl⟩ := loopClass_surjective g
  exact ⟨p, fun i => by rw [hE, hg]⟩

end SectionConjecture.LogBound.PlaneAnchor.Integral
