import SectionConjecture.LogBound.PlaneAnchor.PlaneNodes
import SectionConjecture.LogBound.PlaneAnchor.ProjectionAxis

/-! # The vertical fibres through labelled nodes

At a node abscissa all points on the original curve are unramified. The
normalization of the joined curve has exactly one extra point in this fibre,
on the joining line. The value of the ordinate at the node occurs twice in
this list, with the same ordering of lifts as in the normalization square.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

open AlgebraicGeometry RowSelection

variable {C : SchFT ℂ} {P Q : C.ratPt} {n : ℕ}
  {J : JoiningSection C P Q n} [Fintype J.ι]
  {c d : (Fin n → J.ι) → ℂ}
  (h : (J.L ^ n).Generates (J.planeTriple c d))

theorem chart_rep (x : C.ratPt) (hx : x.val.support ∈ J.movingChart c) :
    PSpace.Rep (PSpace.relPt ((planeMap h).pt x))
      ![x.val.eval (J.ordinate c), 1, x.val.eval (J.movingRatio c d)] := by
  let u : ℂˣ := ((Scheme.isUnit_of_mem_unitOpen hx).map x.val.evalOs).unit
  have hu : (u : ℂ) = x.val.eval (J.planeSection c) := rfl
  have hn : x.val.eval (J.planeSection c) ≠ 0 := hu ▸ u.ne_zero
  have eq : u⁻¹ • ![x.val.eval J.coord, x.val.eval (J.planeSection c),
        x.val.eval (J.planeSection d)] =
      ![x.val.eval (J.ordinate c), 1, x.val.eval (J.movingRatio c d)] := by
    funext i
    change (↑(u⁻¹) : ℂ) * _ = _
    rw [Units.val_inv_eq_inv_val, hu]
    fin_cases i <;> simp [hn, movingRatio, ordinate, Scheme.pt.eval_rinv, mul_comm]
  rw [← eq]
  exact (planeMap_rep h x).unit_smul _

variable (T : Tests J c d) (V : Vertical J c d)

include T V

/-- Identify both coordinates on each preimage in the curve component. -/
theorem at_value (e : Label h) (x : C.ratPt) (he : (planeMap h).pt x = node h e) :
    x.val.support ∈ J.movingChart c ∧
      x.val.eval (J.movingRatio c d) = coords h e 0 ∧ x.val.eval (J.ordinate c) = coords h e 1 := by
  have hx : x.val.support ∈ J.movingChart c :=
    (J.planeSection_regular c).mem_unitOpen.mpr
      ((isUnit_map_iff x.val.evalOs _).mp (isUnit_iff_ne_zero.mpr (finite_coord h T V e x he)))
  have r := chart_rep h x hx
  rw [he] at r
  have s := coords_rep h T V e
  have x0 : x.val.eval (J.movingRatio c d) * 1 = 1 * coords h e 0 := r.cross s 2 1
  have x1 : x.val.eval (J.ordinate c) * 1 = 1 * coords h e 1 := r.cross s 0 1
  exact ⟨hx, by simpa using x0, by simpa using x1⟩

theorem marked (e : Label h) : J.atNode c d (curvePoint h e) := by
  rcases e with j | z
  · left
    exact (at_value h T V _ _ (curvePoint_spec h (.inl j))).2.2.trans
      ((ordinate_zero_iff h T V _).mpr ⟨j, rfl⟩)
  · obtain ⟨ne, h₁, h₂⟩ := double_spec h z
    obtain ⟨hx, vx, wx⟩ := at_value h T V (.inr z) _ h₁
    obtain ⟨_, vy, wy⟩ := at_value h T V (.inr z) _ h₂
    exact Or.inr ⟨_, hx, ne.symm, wy.trans wx.symm, vy.trans vx.symm⟩

theorem abscissa_injective : Function.Injective (fun e => coords h e 0) := by
  intro e f eq
  obtain ⟨hx, vx, wx⟩ := at_value h T V e _ (curvePoint_spec h e)
  obtain ⟨hy, vy, wy⟩ := at_value h T V f _ (curvePoint_spec h f)
  have ew := (V.separated _ hx (marked h T V e) _ hy (vx.trans (eq.trans vy.symm))).2
    (marked h T V f)
  apply coords_injective h T V
  funext i
  fin_cases i
  · exact eq
  · exact wx.symm.trans (ew.trans wy)

/-- The part of the vertical fibre on the original curve. -/
abbrev CurveFibre (e : Label h) :=
  {x : C.ratPt // x.val.support ∈ J.movingChart c ∧
    x.val.eval (J.movingRatio c d) = coords h e 0}

theorem unramified (e : Label h) (x : CurveFibre h e) :
    ∃ v : C.π.Tangent x.val.val, v.raw (J.movingRatio c d) ≠ 0 := by
  obtain ⟨hx, vx, _⟩ := at_value h T V e _ (curvePoint_spec h e)
  exact (V.separated _ hx (marked h T V e) _ x.property.1 (vx.trans x.property.2.symm)).1

omit T V in
theorem finite_curveFibre [IsProjective C.π] (hn : 0 < n)
    (g : (J.L ^ n).Generates (J.axisPair c d)) (e : Label h) :
    Finite (CurveFibre h e) := by
  have := axisMap_finite g hn
  by_cases he : Nonempty (CurveFibre h e)
  · obtain ⟨x⟩ := he
    have hf := (axisMap g).finite_pointsFiber ((axisMap g).pt x.val)
    refine Finite.of_injective (β := {y : C.ratPt // (axisMap g).pt y = (axisMap g).pt x.val})
      (fun y : CurveFibre h e => ⟨y.val, ?_⟩) (fun _ _ he => Subtype.ext (Subtype.mk.inj he))
    have rep (z : CurveFibre h e) :
        PSpace.Rep (PSpace.relPt ((axisMap g).pt z.val)) ![coords h e 0, 1] := by
      have hx := z.property.1
      let u : ℂˣ := ((Scheme.isUnit_of_mem_unitOpen hx).map z.val.val.evalOs).unit
      have hu : (u : ℂ) = z.val.val.eval (J.planeSection c) := rfl
      have hn : z.val.val.eval (J.planeSection c) ≠ 0 := hu ▸ u.ne_zero
      have eq : u⁻¹ • ![z.val.val.eval (J.planeSection d), z.val.val.eval (J.planeSection c)] =
          ![coords h e 0, 1] := by
        funext i
        change (↑(u⁻¹) : ℂ) * _ = _
        rw [Units.val_inv_eq_inv_val, hu]
        fin_cases i <;> simp [← z.property.2, movingRatio, Scheme.pt.eval_rinv, hn, mul_comm]
      rw [← eq]
      exact (axisMap_rep g z.val).unit_smul _
    exact PSpace.relPt_injective ((rep y).unique (rep x))
  · have := not_nonempty_iff.mp he
    infer_instance

/-- Include the point on the line once, at ordinate zero. -/
def read (e : Label h) : Option (CurveFibre h e) → ℂ
  | none => 0
  | some y => y.val.val.eval (J.ordinate c)

/-- The two indices of the ordered branches in this vertical fibre. -/
def branchIndex (e : Label h) (b : Bool) : Option (CurveFibre h e) :=
  match hb : branch h b e with
  | .inl x =>
    have hx := at_value h T V e x (by
      have eq := image_branch h b e
      rw [hb] at eq
      exact eq)
    some ⟨x, hx.1, hx.2.1⟩
  | .inr _ => none

theorem branchIndex_some (e : Label h) (b : Bool) (x : CurveFibre h e) :
    branchIndex h T V e b = some x ↔ branch h b e = .inl x.val := by
  unfold branchIndex
  split <;> rename_i z he <;> simp [he, Subtype.ext_iff]

theorem branchIndex_none (e : Label h) (b : Bool) :
    branchIndex h T V e b = none ↔ ∃ y, branch h b e = .inr y := by
  unfold branchIndex
  split <;> rename_i z he
  · simp [he]
  · exact iff_of_true rfl ⟨z, he⟩

theorem branchIndex_injective (e : Label h) :
    Function.Injective (branchIndex h T V e) := by
  suffices branchIndex h T V e false ≠ branchIndex h T V e true from by
    rintro (_ | _) (_ | _) he
    · rfl
    · exact (this he).elim
    · exact (this he.symm).elim
    · rfl
  intro he
  apply branch_ne h e
  cases v : branchIndex h T V e true with
  | none =>
    obtain ⟨x, hx⟩ := (branchIndex_none h T V e false).mp (he.trans v)
    obtain ⟨y, hy⟩ := (branchIndex_none h T V e true).mp v
    have k := (image_branch h false e).trans (image_branch h true e).symm
    rw [hx, hy] at k ⊢
    exact congrArg Sum.inr (line_injective k)
  | some x =>
    exact ((branchIndex_some h T V e false x).mp (he.trans v)).trans
      ((branchIndex_some h T V e true x).mp v).symm

/-- The two distinguished factors are exactly the factors contributing to
the double root. This also handles the zero root on the joining line. -/
theorem read_iff (e : Label h) (i : Option (CurveFibre h e)) :
    read h e i = coords h e 1 ↔ i ∈ Set.range (branchIndex h T V e) := by
  cases i with
  | none =>
    change 0 = coords h e 1 ↔ _
    rw [eq_comm, ordinate_zero_iff h T V]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨false, (branchIndex_none h T V _ _).mpr ⟨_, rfl⟩⟩
    · rintro ⟨b, hb⟩
      obtain ⟨y, hy⟩ := (branchIndex_none h T V e b).mp hb
      have eq := image_branch h b e
      rw [hy] at eq
      cases e with
      | inl j => exact ⟨j, rfl⟩
      | inr z => exact (double_off_line h T z ⟨y, eq⟩).elim
  | some x =>
    change x.val.val.eval (J.ordinate c) = coords h e 1 ↔ _
    constructor
    · intro eq
      have a := chart_rep h x.val x.property.1
      rw [eq, x.property.2] at a
      have v := PSpace.relPt_injective (a.unique (coords_rep h T V e))
      obtain ⟨b, hb, _⟩ := over h T e (.inl x.val) v
      exact ⟨b, (branchIndex_some h T V e b x).mpr hb⟩
    · rintro ⟨b, hb⟩
      have eq := image_branch h b e
      rw [(branchIndex_some h T V e b x).mp hb] at eq
      exact (at_value h T V e _ eq).2.2

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes
