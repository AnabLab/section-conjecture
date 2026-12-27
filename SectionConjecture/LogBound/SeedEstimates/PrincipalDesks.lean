module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Shrinking
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMapsProofs

/-!
# Principal refinements of a common ordinary base

For step 4 of #2721, trperiod 1129–1155. Intersect principal opens
around the chosen generic mark. Finitely many scalars in the fraction
field of the common base can then be represented on one refinement.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Filter

attribute [local instance] GeometricPeriods.Tin.holds

variable {K : IntermediateField ℚ ℂ}

/-- The principal opens in one marked base. -/
def principal (D₀ D : Desk K) : Prop :=
  ∃ i : D₀ ≤ D, (Desk.arrow i).Principal

namespace principal

variable {D₀ D E : Desk K}

theorem self (D₀ : Desk K) : principal D₀ D₀ := by
  refine ⟨le_rfl, ?_⟩
  rw [Desk.arrow_refl]
  exact Hom.Principal.id

/-- Every principal refinement of a member belongs to the same family. -/
theorem refine_open (h : principal D₀ D) (i : D ≤ E) (p : (Desk.arrow i).Principal) :
    principal D₀ E := by
  obtain ⟨j, q⟩ := h
  refine ⟨j.trans i, ?_⟩
  rw [Desk.arrow_trans j i]
  exact q.comp p

/-- The transition between comparable members is itself principal. -/
theorem transition (h : principal D₀ D) (k : principal D₀ E) (i : D ≤ E) :
    (Desk.arrow i).Principal := by
  obtain ⟨j, p⟩ := h
  have q : (Desk.arrow (j.trans i)).Principal := k.choose_spec
  rw [Desk.arrow_trans j i] at q
  exact Hom.Principal.of_comp p q

/-- Refine a member by inverting a specified nonzero element. -/
theorem inlet (h : principal D₀ D) (r : D.A) (hr : r ≠ 0) :
    ∃ E : Desk K, ∃ i : D ≤ E, principal D₀ E ∧ (Desk.arrow i).Inlet r := by
  obtain ⟨E, i, p⟩ := D.inlet hr
  exact ⟨E, i, h.refine_open i p.principal, p⟩

instance (D₀ : Desk K) : Nonempty (Subtype (principal D₀)) := ⟨⟨D₀, self D₀⟩⟩

/-- Pull the second denominator back to the first open. The pointed
factorization gives the other transition to this same marked desk. -/
instance (D₀ : Desk K) : IsDirectedOrder (Subtype (principal D₀)) where
  directed D E := by
    obtain ⟨i, p⟩ := D.property
    obtain ⟨j, r, q⟩ := E.property
    obtain ⟨F, d, hF, hd⟩ := D.property.inlet ((Desk.arrow i).ψ r)
      ((map_ne_zero_iff _ p.injective).mpr q.ne)
    have unit : IsUnit ((Desk.arrow (i.trans d)).ψ r) := by
      rw [Desk.arrow_trans i d]
      exact hd.unit
    obtain ⟨g, hg, e⟩ := Pass.factor q (Desk.pointed j) (Desk.arrow (i.trans d))
      (Desk.pointed _) unit
    have gp : g.Principal := by
      apply Hom.Principal.of_comp q.principal
      change ((Desk.arrow j).comp g).Principal
      rw [e, Desk.arrow_trans i d]
      exact p.comp hd.principal
    exact ⟨⟨F, hF⟩, d, Desk.le_iff.mpr ⟨g, hg, gp.etale⟩⟩

/-- Represent one scalar on a principal refinement of any chosen member. -/
theorem value (hK : letI := D₀.val.toAlgebra; IsFractionRing D₀.A K)
    (h : principal D₀ D) (b : K) :
    ∃ E : Desk K, ∃ i : D ≤ E, principal D₀ E ∧ (Desk.arrow i).Principal ∧
      ∃ a, E.val a = b := by
  let := D₀.val.toAlgebra
  have : IsFractionRing D₀.A K := hK
  obtain ⟨x, y, hy, e⟩ := IsFractionRing.div_surjective D₀.A b
  change D₀.val x / D₀.val y = b at e
  obtain ⟨i, p⟩ := h
  have hy₀ := nonZeroDivisors.ne_zero hy
  obtain ⟨E, j, hE, hj⟩ := inlet (D₀ := D₀) ⟨i, p⟩ ((Desk.arrow i).ψ y)
    ((map_ne_zero_iff _ p.injective).mpr hy₀)
  have unit : IsUnit ((Desk.arrow (i.trans j)).ψ y) := by
    rw [Desk.arrow_trans i j]
    exact hj.unit
  obtain ⟨z, hz⟩ := unit.exists_left_inv
  have hz' : E.val z * D₀.val y = 1 := by simpa using congrArg E.val hz
  refine ⟨E, j, hE, hj.principal, (Desk.arrow (i.trans j)).ψ x * z, ?_⟩
  rw [map_mul, Desk.arrow_val, ← e, eq_div_iff ((map_ne_zero_iff _ D₀.inj).mpr hy₀),
    mul_assoc, hz', mul_one]

/-- The same representative pulls back to every later member. -/
theorem eventually_value (hK : letI := D₀.val.toAlgebra; IsFractionRing D₀.A K)
    (b : K) : ∀ᶠ T : Subtype (principal D₀) in atTop, ∃ a, T.val.val a = b := by
  obtain ⟨E, _, p, _, a, ha⟩ := value hK (self D₀) b
  filter_upwards [eventually_ge_atTop (⟨E, p⟩ : Subtype (principal D₀))] with T i
  exact ⟨_, (Desk.arrow_val (show E ≤ T.val from i) a).trans ha⟩

/-- A fixed finite matrix has representatives on all sufficiently small opens. -/
theorem eventually_matrix (hK : letI := D₀.val.toAlgebra; IsFractionRing D₀.A K)
    {I J : Type} [Finite I] [Finite J] (M : Matrix J I K) :
    ∀ᶠ T : Subtype (principal D₀) in atTop, ∃ R : Matrix J I T.val.A, R.map T.val.val = M := by
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr fun i =>
    eventually_value hK (M j i)] with T h
  choose R hR using h
  exact ⟨Matrix.of R, Matrix.ext hR⟩

end principal

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

end
