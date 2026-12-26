import SectionConjecture.LogBound.PlaneAnchor.PinchPieces
import Mathlib.Algebra.Module.LinearMap.Rat
import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
import OAI.NumberTheory.Transcendence.Geo.Betti.FinitePt
import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Sum

/-!
# Rank before choosing a basis on the smoothing

The two top classes on the central fibre cannot both pull back independently to
the smoothing. Hence the restriction in degree one misses exactly one dimension
among the waist circles. This uses no spanning claim for loops on the smoothing.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry CategoryTheory Module OAI.NumberTheory.Transcendence Betti

/-- Apply this to the reduced cone from `contract_attachment`. The equivalence
`red` is obtained by comparing both sides to the unreduced normalization cone.
No connecting map needs to be injective. -/
theorem central_rank {S : Scheme.{0}} [Cell.HBFinite] (s : S.pt ℂ)
    {X : Type} [TopologicalSpace X] {K C : Cell (SFT S)} (g : K ⟶ C)
    (red : cohom ℚ X 1 ≃ₗ[ℚ] (Cell.cone g).HB s ℚ 1)
    {G B : Type} [Fintype G] [Fintype B]
    (hk : finrank ℚ (K.HB s ℚ 0) ≤ Fintype.card G)
    (hc : finrank ℚ (C.HB s ℚ 1) ≤ Fintype.card B) :
    finrank ℚ (cohom ℚ X 1) ≤ Fintype.card G + Fintype.card B := by
  let δ := Cell.δB s ℚ g (zero_add 1)
  let r := Cell.pullB s ℚ 1 (Cell.inCone g)
  have hker : LinearMap.ker r ≤ LinearMap.range δ := by
    intro u hu
    exact (Cell.exact_δS_pullS (SFT.anFunctor s) ℚ g (zero_add 1) u).mp hu
  have hk' := ((Submodule.finrank_mono hker).trans δ.finrank_range_le).trans hk
  have hc' := (Submodule.finrank_le (LinearMap.range r)).trans hc
  rw [red.finrank_eq, ← r.finrank_range_add_finrank_ker, Nat.add_comm]
  exact Nat.add_le_add hk' hc'

/-- The smooth curve has one top class, the central fibre two. In
the exact sequence the difference therefore costs exactly one
dimension among the disjoint waist circles. -/
theorem waist_rank {X Y E W : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace W]
    [DiscreteTopology E] [FiniteDimensional ℚ (cohom ℚ W 1)]
    {i : C(E, X)} {f : C(Y, X)} {g : C(W, E)} {j : C(W, Y)}
    (sq : Cx.IsCart (pull ℚ i) (pull ℚ f) (pull ℚ g) (pull ℚ j))
    (hw : Subsingleton (cohom ℚ W 2))
    (hx : finrank ℚ (cohom ℚ X 2) = 2)
    (hy : finrank ℚ (cohom ℚ Y 2) = 1) :
    finrank ℚ (LinearMap.range (pullH ℚ j 1)) + 1 = finrank ℚ (cohom ℚ W 1) := by
  have : FiniteDimensional ℚ (cohom ℚ X 2) :=
    Module.finite_of_finrank_pos (by rw [hx]; decide)
  let d : cohom ℚ W 1 →ₗ[ℚ] cohom ℚ X 2 :=
    (sq.δ (i := 1) (j := 2) rfl).toRatLinearMap
  have hd : LinearMap.ker d = LinearMap.range (pullH ℚ j 1) := by
    ext w
    change sq.δ (i := 1) (j := 2) rfl w = 0 ↔ ∃ u, (pull ℚ j).H 1 u = w
    rw [sq.right_exact]
    constructor
    · rintro ⟨x, y, rfl⟩
      refine ⟨-y, ?_⟩
      rw [(discrete_one E).elim x 0, map_zero, zero_sub, map_neg]
    · rintro ⟨v, rfl⟩
      exact ⟨0, -v, by rw [map_zero, map_neg, zero_sub, neg_neg]⟩
  have hi : LinearMap.range d = LinearMap.ker (pullH ℚ f 2) := by
    ext x
    change (∃ w, sq.δ (i := 1) (j := 2) rfl w = x) ↔ (pull ℚ f).H 2 x = 0
    rw [← sq.left_exact]
    exact and_iff_right ((discrete_two E).elim _ _)
  have hs : Function.Surjective (pullH ℚ f 2) := by
    intro y
    obtain ⟨x, _, h⟩ := (sq.mid_exact (i := 2) 0 y).mp (hw.elim _ _)
    exact ⟨x, h⟩
  have h₁ := (pullH ℚ f 2).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, hx, hy] at h₁
  have h₂ := d.finrank_range_add_finrank_ker
  rw [hi, hd] at h₂
  omega

/-- The upper bound used by `Integral.basis_of_intersections`. Supply
the exactness test on the left via the pinch and `waist_rank` on the right. -/
theorem smooth_rank {S : Scheme.{0}} [Cell.HBFinite] (V : SFT S) (s : S.pt ℂ)
    {X W : Type} [TopologicalSpace X] [TopologicalSpace W]
    [FiniteDimensional ℚ (cohom ℚ X 1)]
    {G B : Type} [Fintype G] [Fintype B]
    {f : C(V.pt s, X)} {j : C(W, V.pt s)}
    (he : ∀ u : cohom ℚ (V.pt s) 1, (∃ v, (pull ℚ f).H 1 v = u) ↔ (pull ℚ j).H 1 u = 0)
    (hx : finrank ℚ (cohom ℚ X 1) ≤ Fintype.card G + Fintype.card B)
    (hw : finrank ℚ (LinearMap.range (pullH ℚ j 1)) + 1 = finrank ℚ (cohom ℚ W 1))
    {E : Type} [Fintype E] (waists : cohom ℚ W 1 ≃ₗ[ℚ] (E → ℚ))
    (edges : Fintype.card E = Fintype.card G + 1) :
    finrank ℚ ((Cell.single V).HB s ℚ 1) ≤ Fintype.card (G ⊕ B ⊕ G) := by
  have := Betti.finite_pt ℚ V s 1
  have : FiniteDimensional ℚ (cohom ℚ W 1) := Module.Finite.equiv waists.symm
  have hker : LinearMap.ker (pullH ℚ j 1) ≤ LinearMap.range (pullH ℚ f 1) := by
    intro u hu
    exact (he u).mpr hu
  have hk := ((Submodule.finrank_mono hker).trans (pullH ℚ f 1).finrank_range_le).trans hx
  rw [waists.finrank_eq, finrank_pi, edges] at hw
  rw [(Cell.singleB s ℚ 1 V).finrank_eq, Fintype.card_sum, Fintype.card_sum,
    ← (pullH ℚ j 1).finrank_range_add_finrank_ker]
  omega

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
