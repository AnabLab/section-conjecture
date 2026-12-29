import OAI.NumberTheory.Transcendence.Lefschetz.IntegralBasis
import OAI.NumberTheory.Transcendence.Geo.Gauge.Ordinary
import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Choose

/-!
# Integral component bases

In degree one, the integral lattice in the rational cohomology of a single
cell lifts to a basis over the integers. This uses detection by loop readings
and does not require a torsion-freeness hypothesis on homology.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Module OAI.NumberTheory.Transcendence Betti

/-- The chosen component row and column indices agree, including in rank zero. -/
structure ComponentBasis (B : Type) [DecidableEq B] {X : Type} [TopologicalSpace X]
    (S : Set X) where
  α : Basis B ℤ (cohom ℤ X 1)
  x : X
  hx : x ∉ S
  q : B → Path x x
  avoids : ∀ i t, q i t ∉ S
  read : ∀ i j, (1 : Matrix B B ℤ) i j = loopValue (q i) (α j)

variable {T : Scheme.{0}} (X : SFT T) (s : T.pt ℂ) {B : Type} [Fintype B] [DecidableEq B]

/-- The integral representatives form a basis in their own right. -/
theorem component_basis_lift (b : Basis B ℚ ((Cell.single X).HB s ℚ 1))
    (hb : (Cell.single X).IntegralBasis s 1 b) :
    ∃ α : Basis B ℤ (cohom ℤ (X.pt s) 1),
      ∀ j, extendH ℤ ℚ _ 1 (α j) = Cell.singleB s ℚ 1 X (b j) := by
  have hinj : Function.Injective hb.coords := by
    intro v w hvw
    have h := congrArg (Cell.singleB s ℚ 1 X) (hb.coords_eq_iff.mp hvw)
    rw [Cell.singleB_castB, Cell.singleB_castB] at h
    apply (Cell.singleB s ℤ 1 X).injective
    refine loopValue_ext fun _ p => Int.cast_injective (α := ℚ) ?_
    have he := congrArg (loopValue (A := ℚ) p) h
    rw [extendH_apply, extendH_apply, loopValue_post, loopValue_post] at he
    exact he
  let e := LinearEquiv.ofBijective hb.coords ⟨hinj, hb.coords_surjective⟩
  let d := (Pi.basisFun ℤ B).map e.symm
  refine ⟨d.map (Cell.singleB s ℤ 1 X), fun j => ?_⟩
  have hd : (Cell.single X).castB s 1 ℤ ℚ (d j) = b j := by
    apply (hb.coords_single_iff (d j) j).mp
    change e (d j) = Pi.single j 1
    unfold d
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  erw [Basis.map_apply, ← Cell.singleB_castB, hd]

/-- Read identity rows in the complement. Only one base point of the complement
is needed. Keep any additional property P of the moved paths. -/
theorem component_basis_at (b : Basis B ℚ ((Cell.single X).HB s ℚ 1))
    (hb : (Cell.single X).IntegralBasis s 1 b)
    (S : Set (X.pt s)) (x : X.pt s) (hx : x ∉ S)
    (P : (unitInterval → X.pt s) → Prop)
    (dual : ∀ v : B → ℤ, ∃ p : Path x x,
      ∀ i, loopValue p (Cell.singleB s ℚ 1 X (b i)) = (v i : ℚ))
    (avoid : ∀ p : Path x x, ∃ q : Path x x, (∀ t, q t ∉ S) ∧ P q ∧ p.Homotopic q) :
    ∃ A : ComponentBasis B S, (∀ i, P (A.q i)) ∧
      ∀ j, extendH ℤ ℚ _ 1 (A.α j) = Cell.singleB s ℚ 1 X (b j) := by
  obtain ⟨α, hα⟩ := component_basis_lift X s b hb
  have row (i : B) : ∃ q : Path x x, (∀ t, q t ∉ S) ∧ P q ∧
      ∀ j, (1 : Matrix B B ℤ) i j = loopValue q (α j) := by
    obtain ⟨p, hp⟩ := dual ((1 : Matrix B B ℤ) i)
    obtain ⟨q, hq, hP, h⟩ := avoid p
    refine ⟨q, hq, hP, fun j => Int.cast_injective (α := ℚ) ?_⟩
    have hread := hp j
    rw [loopValue_homotopic h, ← hα j, extendH_apply, loopValue_post] at hread
    exact hread.symm
  choose q hq using row
  exact ⟨⟨α, x, hx, q, fun i => (hq i).1, fun i => (hq i).2.2⟩, fun i => (hq i).2.1, hα⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
