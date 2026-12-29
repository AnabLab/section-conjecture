import SectionConjecture.LogBound.PlaneAnchor.TwoComponents
import SectionConjecture.LogBound.PlaneAnchor.PinchRank
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Tactic.Choose

/-!
# First Betti number of the central curve

Use the normalization square directly. Classes on the nodes inject into
the degree-zero branch classes. The class equal to one on the original
curve and zero on the joining line separates the branches at the tree
node, adding one more independent class to the kernel of the boundary.
No ordering of the branches or comparison between incidence cones is needed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Normalization

open Module OAI.NumberTheory.Transcendence Betti

variable {E X D : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace D]
  {node : C(E, X)} {k : C(D, X)}

/-- Pull back the point of the original component over a node. -/
private theorem original_branch (m : Normalization node k)
    (meets : ∀ e, node e ∈ Set.range k) (e : E) :
    ∃ (r : m.R) (a : D), m.g r = e ∧ m.branches r = m.inc true a := by
  obtain ⟨a, ha⟩ := meets e
  obtain ⟨r, hr, h⟩ := m.square.pull e (m.inc true a) (by
    change node e = (m.π.comp (m.inc true)) a
    rw [m.factor]; exact ha.symm)
  exact ⟨r, a, hr, h⟩

/-- Count branches using the bound of two points per geometric fibre.
There is no need to construct a global ordered pair of sections. -/
theorem branch_count [Finite E] (m : Normalization node k)
    (fibres : ∀ e, ∃ a b : m.N, ∀ y, m.π y = node e → y = a ∨ y = b) :
    Nat.card m.R ≤ 2 * Nat.card E := by
  choose a b h using fibres
  let t : Bool × E → m.N := fun u => if u.1 then a u.2 else b u.2
  have lift (r : m.R) : ∃ u, t u = m.branches r := by
    rcases h (m.g r) _ (m.square.comm r).symm with ha | hb
    · exact ⟨(true, m.g r), ha.symm⟩
    · exact ⟨(false, m.g r), hb.symm⟩
  choose f hf using lift
  have inj : Function.Injective f := fun r s hrs =>
    m.square.mono' ((hf r).symm.trans ((congrArg t hrs).trans (hf s)))
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] using
    Nat.card_le_card_of_injective f inj

variable [Finite E] [DiscreteTopology E]

/-- The jump between components is independent of all the node classes. -/
private theorem tree_defect (m : Normalization node k)
    (meets : ∀ e, node e ∈ Set.range k) (e : E)
    (tree : node e ∈ Set.range (m.π.comp (m.inc false))) :
    LinearMap.range (pullH ℚ m.g 0) <
      LinearMap.ker (((m.cart ℚ).δ (i := 0) (j := 1) rfl).toRatLinearMap :
        cohom ℚ m.R 0 →ₗ[ℚ] cohom ℚ X 1) := by
  refine lt_of_le_not_ge ?_ ?_
  · rintro _ ⟨u, rfl⟩
    change (m.cart ℚ).δ (i := 0) (j := 1) rfl ((pull ℚ m.g).H 0 u) = 0
    exact ((m.cart ℚ).right_exact (zero_add 1) _).mpr ⟨u, 0, by rw [map_zero, sub_zero]⟩
  intro h
  obtain ⟨r, a, hr, ha⟩ := m.original_branch meets e
  obtain ⟨b, hb⟩ := tree
  obtain ⟨s, hs, hb'⟩ := m.square.pull e (m.inc false b) hb.symm
  obtain ⟨c, hc⟩ := (bijective_pull_H_of_sigma ℚ m.inc m.split 0).surjective
    (fun u => constClass (NormalComponent D m.J u) (if u then 1 else 0))
  have h₁ : (pull ℚ (m.inc true)).H 0 c =
      constClass (NormalComponent D m.J true) 1 := congrFun hc true
  have h₀ : (pull ℚ (m.inc false)).H 0 c =
      constClass (NormalComponent D m.J false) 0 := congrFun hc false
  have hw : (pull ℚ m.branches).H 0 c ∈
      LinearMap.ker (((m.cart ℚ).δ (i := 0) (j := 1) rfl).toRatLinearMap :
        cohom ℚ m.R 0 →ₗ[ℚ] cohom ℚ X 1) :=
    ((m.cart ℚ).right_exact (zero_add 1) _).mpr
      ⟨0, -c, by rw [map_zero, map_neg, zero_sub, neg_neg]⟩
  obtain ⟨u, hu⟩ := h hw
  change (pull ℚ m.g).H 0 u = (pull ℚ m.branches).H 0 c at hu
  have hC := congrArg (value (A := ℚ) r) hu
  have hJ := congrArg (value (A := ℚ) s) hu
  erw [value_pull, value_pull, hr, ha, ← value_pull (m.inc true) c, h₁, value_constClass] at hC
  erw [value_pull, value_pull, hs, hb', ← value_pull (m.inc false) c, h₀, value_constClass] at hJ
  exact one_ne_zero (hC.symm.trans hJ)

/-- Return both hypotheses on the central curve used by smooth_rank.
The cardinality bound follows from two branches over each node.
The tree attachment is the only required point of the joining component. -/
theorem central_bound (m : Normalization node k)
    (meets : ∀ e, node e ∈ Set.range k) (e : E)
    (tree : node e ∈ Set.range (m.π.comp (m.inc false)))
    (count : Nat.card m.R ≤ 2 * Nat.card E)
    [FiniteDimensional ℚ (cohom ℚ D 1)] (line : Subsingleton (cohom ℚ m.J 1))
    {G B : Type} [Fintype G] [Fintype B]
    (edges : Nat.card E = Fintype.card G + 1)
    (hc : finrank ℚ (cohom ℚ D 1) ≤ Fintype.card B) :
    FiniteDimensional ℚ (cohom ℚ X 1) ∧
      finrank ℚ (cohom ℚ X 1) ≤ Fintype.card G + Fintype.card B := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite m.R
  let sq := m.cart ℚ
  let δ : cohom ℚ m.R 0 →ₗ[ℚ] cohom ℚ X 1 :=
    (sq.δ (i := 0) (j := 1) rfl).toRatLinearMap
  let r : cohom ℚ X 1 →ₗ[ℚ] cohom ℚ D 1 :=
    (pullH ℚ (m.inc true) 1).comp (pullH ℚ m.π 1)
  have bij := bijective_pull_H_of_sigma ℚ m.inc m.split 1
  have he : Function.Exact δ r := by
    intro x
    change (pull ℚ (m.inc true)).H 1 ((pull ℚ m.π).H 1 x) = 0 ↔
      ∃ u, sq.δ (i := 0) (j := 1) rfl u = x
    rw [← sq.left_exact, and_iff_right ((discrete_one E).elim _ _)]
    refine ⟨fun h => bij.injective ?_, fun h => by rw [h, map_zero]⟩
    funext u
    cases u
    · exact line.elim _ _
    · exact h.trans (map_zero _).symm
  have onto : Function.Surjective r := by
    intro c
    let y : ∀ u, cohom ℚ (NormalComponent D m.J u) 1
      | true => c
      | false => 0
    obtain ⟨v, hv⟩ := bij.surjective y
    obtain ⟨x, _, hx⟩ := (sq.mid_exact (i := 1) 0 v).mp ((discrete_one m.R).elim _ _)
    refine ⟨x, ?_⟩
    change (pull ℚ (m.inc true)).H 1 ((pull ℚ m.π).H 1 x) = c
    rw [hx]
    exact congrFun hv true
  have inj : Function.Injective (pullH ℚ m.g 0) := by
    intro u v huv
    change (pull ℚ m.g).H 0 u = (pull ℚ m.g).H 0 v at huv
    refine value_ext fun z => ?_
    obtain ⟨a, _, ha, _⟩ := m.original_branch meets z
    have h := congrArg (value (A := ℚ) a) huv
    rwa [value_pull, value_pull, ha] at h
  let : FiniteDimensional ℚ (cohom ℚ m.R 0) := Module.Finite.equiv (nodeEquiv m.R).symm
  let : FiniteDimensional ℚ (cohom ℚ X 1) := Module.Finite.of_exact (f := δ) (g := r) he onto
  refine ⟨inferInstance, ?_⟩
  have hk : finrank ℚ (LinearMap.range (pullH ℚ m.g 0)) < finrank ℚ (LinearMap.ker δ) :=
    Submodule.finrank_lt_finrank_of_lt (m.tree_defect meets e tree)
  rw [LinearMap.finrank_range_of_inj inj, (nodeEquiv E).finrank_eq,
    finrank_pi, ← Nat.card_eq_fintype_card] at hk
  have hδ := δ.finrank_range_add_finrank_ker
  rw [(nodeEquiv m.R).finrank_eq, finrank_pi, ← Nat.card_eq_fintype_card] at hδ
  have hr := r.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp he, LinearMap.range_eq_top.mpr onto, finrank_top] at hr
  omega

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Normalization
