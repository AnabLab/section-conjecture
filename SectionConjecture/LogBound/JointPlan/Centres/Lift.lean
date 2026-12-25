import SectionConjecture.LogBound.JointPlan.Centres.Lift.Marking
import SectionConjecture.LogBound.JointPlan.Centres.Lift.Transport

/-!
# Hodge data at a lift

The marked polynomial chart and the two period markings determine the
Hodge data before imposing the ordinary minor test in §17.3. The output
register retains all monomials of degree below `2 * R - 1`.

The two coordinate identifications of Lemma 17.1 can be constructed
separately. The ordinary one identifies the equation rows. The other
one identifies substitution along the arc. Both respect the constants,
the point jets and the time jets.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

open OAI.NumberTheory.Transcendence.Groups
open Equations.Jet Module

noncomputable section

variable {h R : ℕ} {S : MarkedWires.Shape} {v w : Place}

namespace LiftChart

/-- Ranks at the two lifts at the orders used in Lemma 17.1. -/
structure SameRanks (a : LiftChart S h R v) (b : LiftChart S h R w) : Prop where
  point : ∀ i : Fin R, finrank ℂ (Ambient.Space ℂ a.pointVariables.α (i.val + 1)) =
    finrank ℂ (Ambient.Space ℂ b.pointVariables.α (i.val + 1))
  equations : ∀ i, finrank ℂ (a.eqSpace i) = finrank ℂ (b.eqSpace i)
  arc : ∀ i, finrank ℂ (LinearMap.range (a.subst i)) =
    finrank ℂ (LinearMap.range (b.subst i))

private theorem map_point {σ τ : Type} {n : ℕ}
    (e : Ambient.Space ℂ σ (n + 1) ≃ₗ[ℂ] Ambient.Space ℂ τ (n + 1))
    (p : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    (Ambient.point σ n).map (e.prodCongr p).toLinearMap = Ambient.point τ n := by
  unfold Ambient.point
  rw [LinearEquiv.coe_prodCongr, LinearMap.prodMap_map_prod, Submodule.map_bot,
    Submodule.map_top, LinearMap.range_eq_top_of_surjective _ e.surjective]

private theorem map_time {σ τ : Type} {n : ℕ}
    (e : Ambient.Space ℂ σ (n + 1) ≃ₗ[ℂ] Ambient.Space ℂ τ (n + 1))
    (p : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (he : e 1 = 1) :
    (Ambient.time σ n).map (e.prodCongr p).toLinearMap = Ambient.time τ n := by
  unfold Ambient.time
  rw [LinearEquiv.coe_prodCongr, LinearMap.prodMap_map_prod, Submodule.map_span,
    Set.image_singleton, LinearEquiv.coe_coe, he,
    Submodule.map_top, LinearMap.range_eq_top_of_surjective _ p.surjective]

variable {a : LiftChart S h R v} {b : LiftChart S h R w}

/-- Construct the two systems of coordinates using just the three ranks.
The ordinary chart needs no change of time coordinates. -/
theorem SameRanks.nonempty_coordinates (r : SameRanks a b) :
    Nonempty (Coordinates a.slices b.slices) := by
  have cmp (i : Fin R) := by
    have := Ambient.finite a.pointVariables.α (i.val + 1)
    have := Ambient.finite b.pointVariables.α (i.val + 1)
    exact exists_equiv_augmented (Ambient.constant a.pointVariables.α i.val).toLinearMap
      (Ambient.constant b.pointVariables.α i.val).toLinearMap 1 1
      (map_one (Ambient.constant _ i.val)) (map_one (Ambient.constant _ i.val))
      _ _ (a.eqSpace_le_ker i) (b.eqSpace_le_ker i) (r.point i) (r.equations i)
  have arc (i : Fin R) := by
    have := Ambient.finite a.pointVariables.α (i.val + 1)
    have := Ambient.finite b.pointVariables.α (i.val + 1)
    exact exists_equiv_arc (Ambient.constant a.pointVariables.α i.val).toLinearMap
      (Ambient.constant b.pointVariables.α i.val).toLinearMap 1 1
      (map_one (Ambient.constant _ i.val)) (map_one (Ambient.constant _ i.val))
      (a.subst i) (b.subst i) (a.subst_one i) (b.subst_one i) (r.point i) (r.arc i)
  choose e he _ heq using cmp
  choose u p hu hc hs using arc
  refine ⟨{
    common := fun i ↦ (e i).prodCongr (LinearEquiv.refl ℂ _)
    commonPoint := fun i ↦ map_point (e i) _
    commonTime := fun i ↦ map_time (e i) _ (he i)
    equations := ?_
    arc := fun i ↦ (u i).prodCongr (p i)
    arcPoint := fun i ↦ map_point (u i) (p i)
    arcTime := fun i ↦ map_time (u i) (p i) (hu i)
    substitute := ?_
  }⟩
  · intro i
    change ((a.eqSpace i).prod ⊥).map
      ((e i).prodCongr (LinearEquiv.refl ℂ (Fin i.val → ℂ))).toLinearMap =
        (b.eqSpace i).prod ⊥
    rw [LinearEquiv.coe_prodCongr, LinearMap.prodMap_map_prod, heq, Submodule.map_bot]
  · intro i x
    let y := (show Ambient.Joint a.pointVariables.α i.val from x).1
    let z := (show Ambient.Joint a.pointVariables.α i.val from x).2
    change (u i ((Ambient.constant _ i.val).toLinearMap y • 1), p i (a.subst i y + z)) =
      ((Ambient.constant _ i.val).toLinearMap (u i y) • 1, b.subst i (u i y) + p i z)
    rw [map_smul, hu, hc, map_add, hs]

end LiftChart

variable {e : Even h}

/-- Geometry and column labels at one lift for Lemmas 12.2, 14.3 and 17.1. -/
structure LiftGeometry (S : MarkedWires.Shape) (e : Even h) (R : ℕ) (v : Place) where
  chart : LiftChart S h R v
  marking : Bool → PeriodMarking e
  outputVariables : FI
  outputCoordinates : (chart.pointVariables.α ⊕ Unit) ↪ outputVariables.α
  outputColumns : S.output.α ≃ {m : outputVariables.α →₀ ℕ // m.degree < 2 * R - 1}

namespace LiftGeometry

/-- Last step detected by evaluation at the origin in the arc marking. -/
def omitted (a : LiftGeometry S e R v) (d : ℕ) : ℕ :=
  omittedIndex ((a.marking true).coefficients d).basis

/-- Choose the common rank data at a reference lift. The five lengths
are those of the given sample, before the row charges. -/
def hodge (a : LiftGeometry S e R v) (d : ℕ) (l base eqs X out : ℝ) :
    Ranks.Hodge h d R :=
  symmetricHodge e a.chart.slices l base eqs X out (a.omitted d)
    (omittedIndex_le ((a.marking true).coefficients d).basis)

variable (a : LiftGeometry S e R v) (b : LiftGeometry S e R w)
  (d : ℕ) (l base eqs X out : ℝ)

/-- Read another lift in the same Hodge data, keeping its own two marked
coefficient systems and its own place. -/
def dataOf (c : LiftChart.Coordinates a.chart.slices b.chart.slices)
    (ho : b.omitted d = a.omitted d) (hR : 0 < R) :
    HodgeData S (a.hodge d l base eqs X out) where
  jets := b.chart.toJetDataOf _ c
  absolute_even := e
  order_pos := hR
  coefficient arc := ((b.marking arc).coefficients d).mhs
  weight arc := ((b.marking arc).coefficients d).weight
  types arc := ((b.marking arc).coefficients d).types
  symmetricTypes := symmetricHodge_symmetricTypes e a.chart.slices l base eqs X out
    (a.omitted d) (omittedIndex_le ((a.marking true).coefficients d).basis)
  constant_hodge arc := constant_mem_coefficientFlag _
    ((b.marking arc).coefficients d).unit
  omitted_step := by
    change (coefficientFlag ((b.marking true).coefficients d).basis
      (a.omitted d : ℤ)).map _ = _
    rw [← ho]
    exact omittedIndex_step _ ((b.marking true).coefficients d).unit
  omitted_next := by
    change (coefficientFlag ((b.marking true).coefficients d).basis
      ((a.omitted d : ℤ) + 1)).map _ = _
    rw [← ho]
    exact omittedIndex_next _
  outputVariables := b.outputVariables
  outputCoordinates := b.outputCoordinates
  outputColumns := b.outputColumns

/-- The selected field and embedding are unchanged by transport. -/
theorem atPlace_dataOf (c : LiftChart.Coordinates a.chart.slices b.chart.slices)
    (ho : b.omitted d = a.omitted d) (hR : 0 < R) :
    (a.dataOf b d l base eqs X out c ho hR).jets.atPlace w :=
  b.chart.atPlace_of (a.hodge d l base eqs X out) c

/-- Hodge data of the reference lift at its own place. -/
theorem exists_hodgeData (hR : 0 < R) :
    ∃ data : HodgeData S (a.hodge d l base eqs X out), data.jets.atPlace v :=
  ⟨_, a.atPlace_dataOf a d l base eqs X out (LiftChart.Coordinates.refl _) rfl hR⟩

/-- Construct Hodge data at the given lift using ranks to compare
its jets to those at the reference lift. -/
def data (r : a.chart.SameRanks b.chart) (ho : b.omitted d = a.omitted d)
    (hR : 0 < R) : HodgeData S (a.hodge d l base eqs X out) :=
  a.dataOf b d l base eqs X out r.nonempty_coordinates.some ho hR

/-- The comparison does not change the place or its embedding. -/
theorem atPlace_data (r : a.chart.SameRanks b.chart) (ho : b.omitted d = a.omitted d)
    (hR : 0 < R) : (a.data b d l base eqs X out r ho hR).jets.atPlace w :=
  a.atPlace_dataOf b d l base eqs X out r.nonempty_coordinates.some ho hR

/-- Part (a1) of Lemma 17.1. All the lifts of the sample use one
`Ranks.Hodge`, with the lengths and omitted step of the reference lift. -/
theorem exists_common_hodgeData {J : Type*} (place : J → Place)
    (lift : ∀ j, LiftGeometry S e R (place j))
    (hr : ∀ j, a.chart.SameRanks (lift j).chart)
    (ho : ∀ j, (lift j).omitted d = a.omitted d) (hR : 0 < R) :
    ∃ data : J → HodgeData S (a.hodge d l base eqs X out),
      ∀ j, (data j).jets.atPlace (place j) :=
  ⟨fun j ↦ a.data (lift j) d l base eqs X out (hr j) (ho j) hR,
    fun j ↦ a.atPlace_data (lift j) d l base eqs X out (hr j) (ho j) hR⟩

end LiftGeometry

end

end SectionConjecture.LogBound.JointPlan.Centres
