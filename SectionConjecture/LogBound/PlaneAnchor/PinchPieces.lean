import OAI.NumberTheory.Transcendence.Geo.Betti.Coprod
import OAI.NumberTheory.Transcendence.Geo.Betti.Torus
import OAI.NumberTheory.Transcendence.Geo.Betti.Turn
import OAI.NumberTheory.Transcendence.Geo.Betti.Trace
import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.ContinuousOn

/-! # Contributions of nodes, waist circles and normalization components -/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Module OAI.NumberTheory.Transcendence Betti Analytic

/-- The linear form of the coproduct splitting, including in degrees zero and two. -/
def piecesEquiv {I N : Type} [TopologicalSpace N]
    {Z : I → Type} [∀ i, TopologicalSpace (Z i)] (k : ∀ i, C(Z i, N))
    (split : IsHomeomorph (fun p : Sigma Z => k p.1 p.2)) (n : ℤ) :
    cohom ℚ N n ≃ₗ[ℚ] ∀ i, cohom ℚ (Z i) n :=
  LinearEquiv.ofBijective (LinearMap.pi fun i => pullH ℚ (k i) n)
    (bijective_pull_H_of_sigma ℚ k split n)

private def discreteProd (E Z : Type) [TopologicalSpace E] [DiscreteTopology E]
    [TopologicalSpace Z] : (Σ _ : E, Z) ≃ₜ E × Z where
  toFun y := (y.1, y.2)
  invFun y := ⟨y.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ => continuous_const.prodMk continuous_id
  continuous_invFun := continuous_prod_of_discrete_left.mpr fun i =>
    continuous_sigmaMk (σ := fun _ : E => Z) (i := i)

private def discretePieces (E : Type) [TopologicalSpace E] [DiscreteTopology E] (n : ℤ) :
    cohom ℚ E n ≃ₗ[ℚ] (E → cohom ℚ Unit n) :=
  piecesEquiv (Z := fun _ : E => Unit) (fun i => ContinuousMap.const Unit i)
    (by
      convert ((discreteProd E Unit).trans (Homeomorph.prodUnique E Unit)).isHomeomorph using 1
      rfl) n

/-- The nodes left over after contracting one attachment contribute at most
one generator per point to the reduced cone. -/
def nodeEquiv (E : Type) [TopologicalSpace E] [DiscreteTopology E] :
    cohom ℚ E 0 ≃ₗ[ℚ] (E → ℚ) :=
  (discretePieces E 0).trans (LinearEquiv.piCongrRight fun _ => (constEquiv Unit ℚ ℚ).symm)

/-- The same splitting kills the first cohomology on a discrete set. -/
theorem discrete_one (E : Type) [TopologicalSpace E] [DiscreteTopology E] :
    Subsingleton (cohom ℚ E 1) := by
  have : Subsingleton (cohom ℚ Unit 1) := cohom_subsingleton_unit (by decide)
  exact (discretePieces E 1).injective.subsingleton

/-- Both the nodes and the branch points have zero second cohomology. -/
theorem discrete_two (E : Type) [TopologicalSpace E] [DiscreteTopology E] :
    Subsingleton (cohom ℚ E 2) := by
  have : Subsingleton (cohom ℚ Unit 2) := cohom_subsingleton_unit (by decide)
  exact (discretePieces E 2).injective.subsingleton

/-- Inclusion of one circle into the disjoint union. -/
def waistIn {E : Type} [TopologicalSpace E] (e : E) : C(Circle, E × Circle) :=
  ⟨fun z => (e, z), continuous_const.prodMk continuous_id⟩

theorem split_waists (E : Type) [TopologicalSpace E] [DiscreteTopology E] :
    IsHomeomorph (fun y : Σ _ : E, Circle => waistIn y.1 y.2) := by
  convert (discreteProd E Circle).isHomeomorph using 1
  rfl

/-- The degree-one rank of the waist union comes directly from winding,
without knowing the image of any waist in the smoothing. -/
def waistEquiv (E : Type) [TopologicalSpace E] [DiscreteTopology E] :
    cohom ℚ (E × Circle) 1 ≃ₗ[ℚ] (E → ℚ) := by
  let e := hequiv_unitAddCircle.some.trans
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).toHomotopyEquiv
  let c : cohom ℚ Circle 1 ≃ₗ[ℚ] cohom ℚ ℂˣ 1 :=
    LinearEquiv.ofBijective (pullH ℚ e.toFun 1) (pull_qiso_equiv (A := ℚ) e 1)
  let l : cohom ℚ ℂˣ 1 →ₗ[ℚ] ℚ :=
    { (loopValue (A := ℚ) genLoop) with map_smul' := fun r a => loopValue_smul r genLoop a }
  let w := c.trans (LinearEquiv.ofBijective l loopValue_genLoop_bijective)
  exact (piecesEquiv (Z := fun _ : E => Circle) waistIn (split_waists E) 1).trans
    (LinearEquiv.piCongrRight fun _ => w)

/-- A disjoint union of circles has no top classes in degree two. -/
theorem waist_two (E : Type) [TopologicalSpace E] [DiscreteTopology E] :
    Subsingleton (cohom ℚ (E × Circle) 2) := by
  let e := hequiv_unitAddCircle.some.trans
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).toHomotopyEquiv
  have : Subsingleton (cohom ℚ ℂˣ 2) := cohom_subsingleton_units (by decide) (by decide)
  have : Subsingleton (cohom ℚ Circle 2) :=
    (pull_qiso_equiv (A := ℚ) e 2).injective.subsingleton
  exact (piecesEquiv (Z := fun _ : E => Circle) waistIn (split_waists E) 2).injective.subsingleton

/-- One top class on each smooth connected compact curve, by OAI's trace theorem. -/
def curveTop [TracePurity] {Y : Type} [TopologicalSpace Y] [Plots Y]
    [CompactSpace Y] [ConnectedSpace Y] (hy : BettiRegular Y) (d : PureDim Y 1) :
    cohom ℚ Y 2 ≃ₗ[ℚ] ℚ :=
  LinearEquiv.ofBijective (compactTrace ℚ Y 1) (compactTrace_bijective ℚ hy d)

/-- Use `BettiExcision.proper` for the normalization square. Each normalized
component contributes a top class, independently of all identifications at
branch points. For the two-component curve take `I = Bool` and use
`curveTop` separately on the original normalized component and on the line. -/
theorem central_top_rank {X N E R : Type}
    [TopologicalSpace X] [TopologicalSpace N] [TopologicalSpace E] [TopologicalSpace R]
    [DiscreteTopology E] [DiscreteTopology R]
    {i : C(E, X)} {π : C(N, X)} {g : C(R, E)} {j : C(R, N)}
    (sq : Cx.IsCart (pull ℚ i) (pull ℚ π) (pull ℚ g) (pull ℚ j))
    {I : Type} [Fintype I] {Z : I → Type} [∀ a, TopologicalSpace (Z a)]
    (k : ∀ a, C(Z a, N)) (split : IsHomeomorph (fun p : Sigma Z => k p.1 p.2))
    (top : ∀ a, cohom ℚ (Z a) 2 ≃ₗ[ℚ] ℚ) :
    finrank ℚ (cohom ℚ X 2) = Fintype.card I := by
  have surj : Function.Surjective (pullH ℚ π 2) := by
    intro u
    obtain ⟨v, _, hv⟩ := (sq.mid_exact (i := 2) 0 u).mp ((discrete_two R).elim _ _)
    exact ⟨v, hv⟩
  have inj : Function.Injective (pullH ℚ π 2) := fun _ _ h =>
    sq.joint_inj (i := 1) (j := 2) rfl (discrete_one R) ((discrete_two E).elim _ _) h
  rw [(LinearEquiv.ofBijective _ ⟨inj, surj⟩).finrank_eq,
    ((piecesEquiv k split 2).trans (LinearEquiv.piCongrRight top)).finrank_eq, finrank_pi]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
