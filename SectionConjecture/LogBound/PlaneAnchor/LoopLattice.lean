import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Systems
import OAI.NumberTheory.Transcendence.Geo.Gauge.Ordinary
import OAI.NumberTheory.Transcendence.Geo.Betti.Path

/-!
# A primitive loop basis gives an integral marking

Let `p i` be based loops in one marked fibre whose readings generate, over `ℤ`, the readings of
all based loops on rational degree-one classes, and let `d` be the dual basis of rational
cohomology. `Integral.lattice_at_loops` shows that the marking through `d` is a lattice marking,
so that in every 2-adic arithmetic realization of this marking the arithmetic transports have
matrices in `GL n ℤ_[2]` and the Betti transports have matrices in `GL n ℤ`. This is used in C2
steps 4 and 8 of the plan on issue #2721.

* A rational class with integral readings on all based loops comes from integral cohomology
  (`LoopLattice.exists_extendH_eq`): its character on the fundamental group takes values in `ℤ`,
  and characters are the same as degree-one classes (`Betti.character_bijective`).
* Hence each `d j` is an integral class. Conversely, the coordinates of an integral class in the
  basis `d` are its readings on the loops `p i`, which are integers. So `d` spans exactly the
  image of integral cohomology (`LoopLattice.integralBasis_of_loops`).
* `BettiMarkingLaws` extends `d` to a marking, spreads the lattice property from the given mark
  to all marks, and deduces the integrality of the arithmetic realizations.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Integral

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Betti

namespace LoopLattice

/-- A rational degree-one class with integral readings on all loops at `x` comes from integral
cohomology. -/
theorem exists_extendH_eq {T : Type} [TopologicalSpace T] [PathConnectedSpace T] (x : T)
    (u : cohom ℚ T 1) (h : ∀ q : Path x x, ∃ a : ℤ, (a : ℚ) = loopValue q u) :
    ∃ v : cohom ℤ T 1, extendH ℤ ℚ T 1 v = u := by
  have h' (g : Additive (FundamentalGroup T x)) : ∃ a : ℤ, (a : ℚ) = character x u g := by
    obtain ⟨q, rfl⟩ := loopClass_surjective g
    exact h q
  choose χ hχ using h'
  obtain ⟨v, hv⟩ := (character_bijective (A := ℤ) (x := x)).2
    (AddMonoidHom.mk' χ fun a b => Int.cast_injective (α := ℚ) <| by
      rw [Int.cast_add, hχ, hχ, hχ, map_add])
  refine ⟨v, loopValue_ext_based (x := x) fun q => ?_⟩
  rw [extendH_apply, loopValue_post, ← character_class v q, hv]
  exact hχ (loopClass q)

/-- A basis of rational degree-one cohomology of a fibre that is dual to a primitive system of
based loops is a basis of the image of integral cohomology. -/
theorem integralBasis_of_loops {S : Scheme.{0}} {n : Type} [Fintype n] [DecidableEq n]
    (X : SFT S) (s : S.pt ℂ) (x : X.pt s) [PathConnectedSpace (X.pt s)] (p : n → Path x x)
    (d : Basis n ℚ ((Cell.single X).HB s ℚ 1))
    (hd : ∀ i j, loopValue (p i) (Cell.singleB _ ℚ 1 X (d j)) = if j = i then 1 else 0)
    (span : ∀ q : Path x x, ∃ a : n → ℤ, ∀ u : cohom ℚ (X.pt s) 1,
      loopValue q u = ∑ i, (a i : ℚ) * loopValue (p i) u) :
    (Cell.single X).IntegralBasis s 1 d := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := exists_extendH_eq x (Cell.singleB s ℚ 1 X (d j)) fun q => by
      obtain ⟨a, ha⟩ := span q
      exact ⟨a j, by simp [ha, hd]⟩
    refine ⟨(Cell.singleB s ℤ 1 X).symm v, (Cell.singleB s ℚ 1 X).injective ?_⟩
    rw [Cell.singleB_castB, LinearEquiv.apply_symm_apply, hv]
  · rintro _ ⟨v, rfl⟩
    refine (d.mem_span_iff_repr_mem ℤ _).mpr fun i => ?_
    refine ⟨loopValue (p i) (Cell.singleB s ℤ 1 X v), ?_⟩
    have key (w : (Cell.single X).HB s ℚ 1) :
        loopValue (p i) (Cell.singleB s ℚ 1 X w) = d.repr w i := by
      conv_lhs => rw [← d.sum_repr w]
      simp only [map_sum, map_smul, loopValue_smul, hd]
      simp
    rw [← key, Cell.singleB_castB, extendH_apply, loopValue_post]
    rfl

end LoopLattice

/-- A primitive system of loops is dual to an integral marking.
Only the periods of rational classes on these loops are used. -/
theorem lattice_at_loops [BettiMarkingLaws] {H : Hall} {n : Type}
    [Fintype n] [DecidableEq n] (X : SchFT H.A) (hX : Compatible (Cell.single X))
    (s : H.Mark) (x : X.pt (H.seat (H.loc s)))
    [PathConnectedSpace (X.pt (H.seat (H.loc s)))]
    (p : n → Path x x)
    (d : Basis n ℚ ((Cell.single X).HB (H.seat (H.loc s)) ℚ 1))
    (hd : ∀ i j, loopValue (p i) (Cell.singleB _ ℚ 1 X (d j)) =
      if j = i then 1 else 0)
    (span : ∀ q : Path x x, ∃ a : n → ℤ,
      ∀ u : cohom ℚ (X.pt (H.seat (H.loc s))) 1,
        loopValue q u = ∑ i, (a i : ℚ) * loopValue (p i) u) :
    ∃ m : Marking H n (Cell.single X) 1,
      m.b s = d ∧ m.Lattice ∧
      ∀ V : ArithmeticSystem 2 H n, m.DefinesArithmeticTransport V →
        V.Integral ∧ V.BettiIntegral := by
  have hS := BettiMarkingLaws.solid hX
  obtain ⟨m, hm, -⟩ := BettiMarkingLaws.marking hS s d
  have hl : m.Lattice := BettiMarkingLaws.integral_basis hS m s <| by
    rw [hm]
    exact LoopLattice.integralBasis_of_loops X _ x p d hd span
  exact ⟨m, hm, hl, fun V hV => BettiMarkingLaws.integral hV hl⟩

end SectionConjecture.LogBound.PlaneAnchor.Integral
