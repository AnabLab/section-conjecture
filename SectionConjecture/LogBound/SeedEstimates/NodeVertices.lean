import SectionConjecture.LogBound.SeedEstimates.TicketDecoding
import SectionConjecture.LogBound.SeedEstimates.DeskSums

/-!
# The integral vertices and the intertwiners of the H diagram of a plan

Trmark 188–211 and 299–318 (#2120, H certificate). Every vertex of the H diagram of a plan
(`Plan.Node`, `TicketDecoding`) carries the integral vertex of its subplan
(`Plan.nodeVertex`, from `Plan.integralVertex` of #5199), with the restriction of the inputs.
`Plan.edge_route`: every arrow of the H diagram, as an integer matrix (`Plan.edgeInt`),
intertwines the integral transports at its two ends on every arithmetic path.

* For a `map` or a `comap` this is `Arrow.cleared_route` (#5199) for the cleared arrow, in the
  bases of the two subplans.
* For the block injections and projections of a sum it is `IntegralVertex.trZ_sum`: the
  transport of the sum vertex is the block sum of the transports of the summands, whatever the
  choices of the three integral vertices.

This is the intertwiner hypothesis of the central arrow of each arrow of the H diagram
(`Sources.placedArrow`).
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period Motion
open scoped LaurentSeries

section Blocks

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (A : Matrix I I ℤ_[2]) (B : Matrix J J ℤ_[2])

omit [DecidableEq J] in
/-- The injection of the first summand intertwines it with the block sum. -/
theorem blockInl_route :
    (blockInl I J).map (Int.castRingHom ℤ_[2]) * A =
      fromBlocks A 0 0 B * (blockInl I J).map (Int.castRingHom ℤ_[2]) := by
  rw [blockInl, fromRows_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _)]
  simp only [fromRows_mul, fromBlocks_mul_fromRows, Matrix.one_mul,
    Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, add_zero]

omit [DecidableEq I] in
/-- The injection of the second summand intertwines it with the block sum. -/
theorem blockInr_route :
    (blockInr I J).map (Int.castRingHom ℤ_[2]) * B =
      fromBlocks A 0 0 B * (blockInr I J).map (Int.castRingHom ℤ_[2]) := by
  rw [blockInr, fromRows_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _)]
  simp only [fromRows_mul, fromBlocks_mul_fromRows, Matrix.one_mul,
    Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, zero_add]

omit [DecidableEq J] in
/-- The projection onto the first summand intertwines the block sum with it. -/
theorem blockFst_route :
    (blockFst I J).map (Int.castRingHom ℤ_[2]) * fromBlocks A 0 0 B =
      A * (blockFst I J).map (Int.castRingHom ℤ_[2]) := by
  rw [blockFst, fromCols_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _)]
  simp only [mul_fromCols, fromCols_mul_fromBlocks, Matrix.one_mul,
    Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, add_zero]

omit [DecidableEq I] in
/-- The projection onto the second summand intertwines the block sum with it. -/
theorem blockSnd_route :
    (blockSnd I J).map (Int.castRingHom ℤ_[2]) * fromBlocks A 0 0 B =
      B * (blockSnd I J).map (Int.castRingHom ℤ_[2]) := by
  rw [blockSnd, fromCols_map, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _)]
  simp only [mul_fromCols, fromCols_mul_fromBlocks, Matrix.one_mul,
    Matrix.zero_mul, Matrix.mul_one, Matrix.mul_zero, zero_add]

end Blocks

variable {H : Hall} {R : Type} [CommRing R] [Tangent.Current]
    {φ : EmbeddingReturn H → R →+* ℂ} {i : FI} {U : EmbeddingReturn H → PointComparison i}
    {F : ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L⸨X⸩ i}

/-- **The integral vertex at every vertex of the H diagram**: that of its subplan, chosen once by
`Plan.integralVertex` for the restriction of the inputs. -/
def Plan.nodeVertex (p : Plan φ i U F) (inputs : ∀ s ∈ p.inputs, OnDesk s.shot 1)
    (n : p.Node) : IntegralVertex (p.nodeSub n).X ((p.nodeSub n).plan.basis (fun _ => 1)) :=
  (p.nodeSub n).plan.integralVertex (fun s hs => inputs s (p.nodeSub_inputs n hs))

/-- **Every arrow of the H diagram intertwines the integral transports at its two ends**, on
every arithmetic path: the cleared arrows by `Arrow.cleared_route`, the block injections and
projections of a sum by `IntegralVertex.trZ_sum`. -/
theorem Plan.edge_route (p : Plan φ i U F) (inputs : ∀ s ∈ p.inputs, OnDesk s.shot 1)
    (e : p.Edge) (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    (p.edgeInt e).map (Int.castRingHom ℤ_[2]) *
        ((p.nodeVertex inputs (p.edgeSrc e)).integral.trZ s t r).val =
      ((p.nodeVertex inputs (p.edgeTgt e)).integral.trZ s t r).val *
        (p.edgeInt e).map (Int.castRingHom ℤ_[2]) := by
  induction p with
  | fuel _ => exact Empty.elim e
  | @plus i j _ _ _ _ a b left right =>
    have ia : ∀ s ∈ a.inputs, OnDesk s.shot 1 := fun s hs => inputs s (List.mem_append_left _ hs)
    have ib : ∀ s ∈ b.inputs, OnDesk s.shot 1 :=
      fun s hs => inputs s (List.mem_append_right _ hs)
    have sum := IntegralVertex.trZ_sum_val (a.integralVertex ia) (b.integralVertex ib)
      ((a.plus b).integralVertex inputs) s t r
    rcases e with ((_ | _) | (_ | _)) | (e | e)
    · show (blockInl i.α j.α).map (Int.castRingHom ℤ_[2]) *
          ((a.integralVertex ia).integral.trZ s t r).val =
        (((a.plus b).integralVertex inputs).integral.trZ s t r).val *
          (blockInl i.α j.α).map (Int.castRingHom ℤ_[2])
      rw [sum]
      exact blockInl_route _ _
    · show (blockInr i.α j.α).map (Int.castRingHom ℤ_[2]) *
          ((b.integralVertex ib).integral.trZ s t r).val =
        (((a.plus b).integralVertex inputs).integral.trZ s t r).val *
          (blockInr i.α j.α).map (Int.castRingHom ℤ_[2])
      rw [sum]
      exact blockInr_route _ _
    · show (blockFst i.α j.α).map (Int.castRingHom ℤ_[2]) *
          (((a.plus b).integralVertex inputs).integral.trZ s t r).val =
        ((a.integralVertex ia).integral.trZ s t r).val *
          (blockFst i.α j.α).map (Int.castRingHom ℤ_[2])
      rw [sum]
      exact blockFst_route _ _
    · show (blockSnd i.α j.α).map (Int.castRingHom ℤ_[2]) *
          (((a.plus b).integralVertex inputs).integral.trZ s t r).val =
        ((b.integralVertex ib).integral.trZ s t r).val *
          (blockSnd i.α j.α).map (Int.castRingHom ℤ_[2])
      rw [sum]
      exact blockSnd_route _ _
    · exact left ia e
    · exact right ib e
  | map a f agree epi child =>
    rcases e with _ | e
    · exact Arrow.cleared_route agree (a.integralVertex inputs)
        ((a.map f agree epi).integralVertex inputs) s t r
    · exact child inputs e
  | comap b f agree mono child =>
    rcases e with _ | e
    · exact Arrow.cleared_route agree ((b.comap f agree mono).integralVertex inputs)
        (b.integralVertex inputs) s t r
    · exact child inputs e

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
